import Noctium.Frontend.Core.Coins

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

private def maybeReturnBinding (environment : Bindings) (name : String) :
    Option (Ty × TSyntax `term) := do
  let (_, ty, expression) ← environment.find? (fun binding => binding.1 == name)
  pure (ty, expression)

private def sourceSpanValueTerm (span : SourceSpan) : CommandElabM (TSyntax `term) := do
  `({ file := $(stringTerm span.file), line := $(natTerm span.line),
      column := $(natTerm span.column) : Noctium.SourceSpan })

private def maybeCompositeTypeTerm (type : Types.CompositeType) : CommandElabM (TSyntax `term) := do
  match type with
  | .scalar ty => `(Noctium.Types.CompositeType.scalar $(← tyTerm ty))
  | .structure id => `(Noctium.Types.CompositeType.structure $(stringTerm id))
  | .bytes length => `(Noctium.Types.CompositeType.bytes $(natTerm length))
  | _ => throwError "returnMaybe nested records only support scalar leaves, fixed bytes, and named structs"

private def returnMaybeListFieldTySupported : Ty → _root_.Bool
  | .native => _root_.Bool.true
  | .bool => _root_.Bool.true
  | .uint _ => _root_.Bool.true
  | _ => _root_.Bool.false

private def flatMaybeRecordId (head : OptionalRecordHead) : Option String := do
  let .structure typeId := head.type | none
  let declaration ← head.environment.structures.find? (·.id == typeId)
  guard (!declaration.fields.isEmpty)
  let fields := head.fieldPaths.map fun (_, name, ty) => (name, ty)
  guard (!fields.isEmpty)
  guard (fields.all fun (_, ty) => returnMaybeListFieldTySupported ty)
  guard (head.fields == fields)
  pure typeId

private def maybeRecordTypeId (contractName recordId : String) : CommandElabM String := do
  let recordName := (recordId.splitOn ".").getLast!
  let typeId := s!"{contractName}.Maybe{recordName}"
  unless Types.validDeclId typeId do
    throwError "generated record Maybe type id is invalid"
  pure typeId

private def recordMaybeEnvironment (environment : Types.CompositeEnv) (recordId typeId : String)
    (span : SourceSpan) : CommandElabM (TSyntax `term) := do
  unless environment.structures.any (·.id == recordId) do
    throwError s!"List record declaration '{recordId}' is missing"
  let expectedFields : List (String × Types.CompositeType) := [
    ("is_some", .scalar .bool),
    ("value", .structure recordId)
  ]
  if environment.enumerations.any (·.id == typeId) then
    throwError s!"generated record Maybe type id '{typeId}' collides with an enum"
  if environment.structures.any (·.id == typeId) then
    throwError s!"generated record Maybe type id '{typeId}' collides with another structure"
  let sourceStructures ← environment.structures.toArray.mapM fun declaration => do
    let sourceFields ← declaration.fields.toArray.mapM fun field => do
      let name := stringTerm field.name
      let fieldType ← maybeCompositeTypeTerm field.type
      let fieldSpan ← sourceSpanValueTerm field.span
      `(Noctium.Types.Field.mk $name $fieldType $fieldSpan)
    let id := stringTerm declaration.id
    let declarationSpan ← sourceSpanValueTerm declaration.span
    `(Noctium.Types.StructDecl.mk $id [$sourceFields,*] $declarationSpan)
  let generated : Types.StructDecl := {
    id := typeId
    fields := expectedFields.map fun (name, type) => {name, type, span}
    span
  }
  let extended : Types.CompositeEnv := {
    environment with structures := environment.structures ++ [generated]
  }
  match Types.compileType extended (.structure typeId) with
    | .ok _ => pure ()
    | .error diagnostic => throwError diagnostic.message
  let typeIdTerm := stringTerm typeId
  let recordIdTerm := stringTerm recordId
  let isSomeName := stringTerm "is_some"
  let isSomeType ← `(Noctium.Types.CompositeType.scalar $(← tyTerm .bool))
  let isSomeSpan ← sourceSpanValueTerm span
  let isSomeField ← `(Noctium.Types.Field.mk $isSomeName $isSomeType $isSomeSpan)
  let valueName := stringTerm "value"
  let valueType ← `(Noctium.Types.CompositeType.structure $recordIdTerm)
  let valueSpan ← sourceSpanValueTerm span
  let valueField ← `(Noctium.Types.Field.mk $valueName $valueType $valueSpan)
  let generatedSpan ← sourceSpanValueTerm span
  let generatedTerm ← `(Noctium.Types.StructDecl.mk $typeIdTerm [$isSomeField, $valueField] $generatedSpan)
  let allStructures := sourceStructures.push generatedTerm
  let term ← `(Noctium.Types.CompositeEnv.mk [$allStructures,*]
    ([] : List Noctium.Types.EnumDecl))
  pure term

private def elaborateRecordMaybeReturn (contractName : String) (label : TSyntax `ident)
    (presentExpression : TSyntax `term)
    (statement : TSyntax `nlreturn) (state : EntryEffects) (head : OptionalRecordHead) :
    CommandElabM EntryEffects := do
  let some recordId := flatMaybeRecordId head
    | throwErrorAt statement
      "returnMaybe record payload must be a checked Native, Bool, or UInt List record"
  let labelName := label.getId.toString
  let typeId ← maybeRecordTypeId contractName recordId
  let compositeType ← `(Noctium.Types.CompositeType.structure $(stringTerm typeId))
  let span ← spanTerm statement
  let file ← getFileName
  let fileMap ← getFileMap
  let position := fileMap.toPosition (statement.raw.getPos?.getD 0)
  let spanValue : SourceSpan := {
    file
    line := position.line
    column := position.column + 1
  }
  let environmentTerm ←
    recordMaybeEnvironment head.environment recordId typeId spanValue
  let isSomeReturnName := s!"{labelName}_is_some"
  let valueReturnNames := head.fieldPaths.map fun (_, field, _) => s!"{labelName}_value_{field}"
  let physicalNames := isSomeReturnName :: valueReturnNames
  let physicalNameTerms := physicalNames.toArray.map stringTerm
  for returnName in physicalNames do
    if state.env.any (fun binding => binding.1 == returnName) then
      throwErrorAt label s!"structured return field '{returnName}' collides with an input or read binding"
  let isSomeReturn ← `(Noctium.Output.mk $(stringTerm isSomeReturnName) Noctium.Ty.native
    (Noctium.Expr.cast Noctium.Ty.native $presentExpression) $span)
  let mut returnTerms := #[isSomeReturn]
  for ((_, fieldName, fieldTy), returnName) in head.fieldPaths.zip valueReturnNames do
    let bindingName := s!"{head.recordName}_{fieldName}"
    let expectedNominalUInt := head.nominalUIntFields.lookup fieldName
    let actualNominalUInt := (state.nominalUIntBindings.lookup bindingName).join
    unless actualNominalUInt == expectedNominalUInt do
      throwErrorAt statement
        s!"returnMaybe record field '{bindingName}' does not match its declared nominal UInt identity"
    let some (bindingTy, fieldExpression) := maybeReturnBinding state.env bindingName
      | throwErrorAt statement s!"returnMaybe record field '{bindingName}' is not a typed binding"
    unless bindingTy == fieldTy do
      throwErrorAt statement s!"returnMaybe record field '{bindingName}' has the wrong type"
    -- Keep the physical ledger ABI Native. The logical return view restores the
    -- checked Bool or UInt field type for host reconstruction.
    let canonicalField ← if fieldTy == .native then pure fieldExpression else
      `(Noctium.Expr.cast Noctium.Ty.native $fieldExpression)
    let fieldReturn ← `(Noctium.Output.mk $(stringTerm returnName) Noctium.Ty.native
      $canonicalField $span)
    returnTerms := returnTerms.push fieldReturn
  let orderedNominalUIntFields := head.fieldPaths.filterMap fun (fieldPath, fieldName, _) =>
    (head.nominalUIntFields.lookup fieldName).map fun nominalUInt => (fieldPath, nominalUInt)
  let nominalUIntFieldTerms ← orderedNominalUIntFields.toArray.mapM fun (fieldPath, nominalUInt) => do
    let name := stringTerm nominalUInt.name
    let maximum := natTerm nominalUInt.maximum
    let nominalUIntTerm ← `({name := $name, maximum := $maximum : Noctium.NominalUIntType})
    let path := (#[(stringTerm "value")] ++ fieldPath.toArray.map stringTerm)
    `(Noctium.NominalUIntReturnField.mk [$path,*] $nominalUIntTerm)
  let view ← `({
    name := $(stringTerm labelName)
    environment := $environmentTerm
    type := $compositeType
    fields := [$physicalNameTerms,*]
    nominalUIntFields := [$nominalUIntFieldTerms,*]
    : Noctium.ReturnView })
  pure {state with
    returns := state.returns ++ returnTerms
    returnViews := state.returnViews.push view
  }

private def elaborateMaybeReturn (contractName : String) (label : TSyntax `ident)
    (presentName payloadName : TSyntax `ident) (statement : TSyntax `nlreturn)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let labelName := label.getId.toString
  let presentBindingName := presentName.getId.toString
  let payloadBindingName := payloadName.getId.toString
  let some (.bool, presentExpression) := maybeReturnBinding state.env presentBindingName
    | throwErrorAt presentName "returnMaybe tag must reference a Bool binding"
  if let some head := state.optionalRecordHeads.find? fun candidate =>
      candidate.presentName == presentBindingName && candidate.recordName == payloadBindingName then
    return ← elaborateRecordMaybeReturn contractName label presentExpression
      statement state head
  let some (payloadType, payloadExpression) := maybeReturnBinding state.env payloadBindingName
    | throwErrorAt payloadName "returnMaybe payload must reference a scalar binding"
  let zeroWidthBytes := payloadType == .bytes 0
  let typedPayload : Option (String × Types.CompositeType) := match payloadType with
    | .bytes 0 => some ("MaybeBytes0", .bytes 0)
    | .bytes length => some (s!"MaybeBytes{length}", .bytes length)
    | .opaqueBytes => some ("MaybeOpaqueBytes", .scalar .opaqueBytes)
    | .opaqueString => some ("MaybeOpaqueString", .scalar .opaqueString)
    | .jubjubScalar => some ("MaybeJubjubScalar", .scalar .jubjubScalar)
    | .jubjubPoint => some ("MaybeJubjubPoint", .scalar .jubjubPoint)
    | .foreign kind =>
      some (s!"Maybe{kind.sourceName}", .scalar (.foreign kind))
    | _ => none
  let typeId ← match typedPayload with
  | some (suffix, _) => do
      let id := s!"{contractName}.{suffix}"
      unless Types.validDeclId id do
        throwErrorAt statement "generated Maybe type id is invalid"
      pure id
  | none =>
    match Noctium.Types.Maybe.scalarTypeId contractName payloadType with
    | .ok value => pure value
    | .error message => throwErrorAt statement message
  let typeIdTerm := stringTerm typeId
  let span ← spanTerm statement
  let fieldTypes ← match typedPayload with
    | some (_, type) => pure [("is_some", Types.CompositeType.scalar .bool), ("value", type)]
    | none => do
      let fields ← match Noctium.Types.Maybe.scalarFieldTypes payloadType with
        | .ok value => pure value
        | .error message => throwErrorAt statement message
      pure (fields.map fun (name, ty) => (name, Types.CompositeType.scalar ty))
  let mut fieldTerms := #[]
  for (fieldName, fieldType) in fieldTypes do
    let fieldNameTerm := stringTerm fieldName
    let fieldTypeTerm ← maybeCompositeTypeTerm fieldType
    fieldTerms := fieldTerms.push (← `({ name := $fieldNameTerm, type := $fieldTypeTerm, span := $span : Noctium.Types.Field }))
  let structureTerm ← `({ id := $typeIdTerm, fields := [$fieldTerms,*], span := $span : Noctium.Types.StructDecl })
  let environmentTerm ← `({ structures := [$structureTerm] : Noctium.Types.CompositeEnv })
  let environment : Types.CompositeEnv := {
    structures := [{id := typeId, fields := fieldTypes.map fun (name, type) => {name, type, span := {}}}]
  }
  match Types.compileType environment (.structure typeId) with
  | .ok _ => pure ()
  | .error diagnostic => throwErrorAt statement diagnostic.message
  -- Bytes0 has one typed value and no payload lanes. Keep its output so its
  -- expression assertions survive, while the logical return view maps only
  -- the Bool tag to a physical return field.
  let canonicalPayload ← if zeroWidthBytes || payloadType.isJubjub then
      pure payloadExpression
    else do
    let payloadDefault ← match payloadType with
      | .native => `(Noctium.Expr.native 0)
      | .bool => `(Noctium.Expr.bool Bool.false)
      | .uint maximum => `(Noctium.Expr.uint $(natTerm maximum) 0)
      | .bytes length => do
        if length > maxByteLiteralLength then
          throwErrorAt statement "byte default exceeds the materialization budget"
        let zeros ← natListTerm (List.replicate length 0)
        `(Noctium.Expr.bytesLiteral $(natTerm length) $zeros)
      | .opaqueBytes => `(Noctium.Expr.opaqueBytesEmpty)
      | .opaqueString => `(Noctium.Expr.opaqueStringEmpty)
      | .foreign kind => do
        let curve ← foreignCurveTerm kind.curve
        match kind with
        | .base _ => `(Noctium.Expr.foreignBase $curve 0)
        | .scalar _ => `(Noctium.Expr.foreignScalar $curve 0)
        | .point _ => `(Noctium.Expr.foreignIdentity $curve)
      | _ => throwErrorAt statement "returnMaybe payload must be a scalar"
    `(Noctium.Expr.select $presentExpression $payloadExpression $payloadDefault)
  let isSomeReturnName := s!"{labelName}_is_some"
  let payloadReturnName := s!"{labelName}_value"
  let jubjubPointReturnNames := if payloadType == .jubjubPoint then
      [s!"{payloadReturnName}_x", s!"{payloadReturnName}_y"]
    else []
  let curveReturnNames := match payloadType with
    | .jubjubScalar => [payloadReturnName]
    | .jubjubPoint => jubjubPointReturnNames
    | .foreign kind =>
      let suffixes := match kind with
        | .base _ | .scalar _ => ["low", "high"]
        | .point _ => ["x_low", "x_high", "y_low", "y_high", "identity"]
      (suffixes.take kind.encodedFieldCount).map fun suffix => s!"{payloadReturnName}_{suffix}"
    | _ => []
  let legacyPhysicalReturnNames := if zeroWidthBytes then [isSomeReturnName]
    else [isSomeReturnName, payloadReturnName]
  let packedByteLength := match payloadType with
    | .bytes length => if length > 0 then some length else none
    | _ => none
  let packedByteReturnNames : Option (List String) := packedByteLength.map fun length =>
    (List.range ((length + 30) / 31)).map fun index => s!"{payloadReturnName}_chunk_{index}"
  let physicalReturnNames := if !curveReturnNames.isEmpty then
      isSomeReturnName :: curveReturnNames
    else match packedByteReturnNames with
      | some names => isSomeReturnName :: names
      | none => legacyPhysicalReturnNames
  let collisionReturnNames := if !curveReturnNames.isEmpty then
      isSomeReturnName :: curveReturnNames
    else match packedByteReturnNames with
      | some names => isSomeReturnName :: names
      | none => [isSomeReturnName, payloadReturnName]
  for returnName in collisionReturnNames do
    if state.env.any (fun binding => binding.1 == returnName) then
      throwErrorAt label s!"structured return field '{returnName}' collides with an input or read binding"
  let isSomeReturn ← `({ name := $(stringTerm isSomeReturnName), ty := Noctium.Ty.native, value := (Noctium.Expr.cast Noctium.Ty.native $presentExpression), span := $span : Noctium.Output })
  let mut returnTerms := #[isSomeReturn]
  if payloadType == .jubjubScalar then
    let nativePayload ← `(Noctium.Expr.jubjubScalarToNative $payloadExpression)
    let zero ← `(Noctium.Expr.native 0)
    let canonicalNative ← `(Noctium.Expr.select $presentExpression $nativePayload $zero)
    let payloadReturn ← `(Noctium.Output.mk $(stringTerm payloadReturnName) Noctium.Ty.native $canonicalNative $span)
    returnTerms := returnTerms.push payloadReturn
  else if payloadType == .jubjubPoint then
    let x ← `(Noctium.Expr.jubjubCoordinate $payloadExpression 0)
    let y ← `(Noctium.Expr.jubjubCoordinate $payloadExpression 1)
    let xZero ← `(Noctium.Expr.native 0)
    let yIdentity ← `(Noctium.Expr.native 1)
    let canonicalX ← `(Noctium.Expr.select $presentExpression $x $xZero)
    let canonicalY ← `(Noctium.Expr.select $presentExpression $y $yIdentity)
    let xName := stringTerm (jubjubPointReturnNames[0]!)
    let yName := stringTerm (jubjubPointReturnNames[1]!)
    let xReturn ← `(Noctium.Output.mk $xName Noctium.Ty.native $canonicalX $span)
    let yReturn ← `(Noctium.Output.mk $yName Noctium.Ty.native $canonicalY $span)
    returnTerms := returnTerms.push xReturn |>.push yReturn
  else if let .foreign kind := payloadType then
    let kindTerm ← foreignKindTerm kind
    for (returnName, index) in curveReturnNames.zipIdx do
      let value ← `(Noctium.Expr.foreignEncodedField
        (kind := $kindTerm)
        $canonicalPayload $(natTerm index))
      let foreignReturn ← `(Noctium.Output.mk $(stringTerm returnName) Noctium.Ty.native $value $span)
      returnTerms := returnTerms.push foreignReturn
  else
    for (returnName, index) in (packedByteReturnNames.getD []).zipIdx do
      let chunk ← `(Noctium.Output.mk $(stringTerm returnName) Noctium.Ty.native
        (Noctium.Expr.bytesField $canonicalPayload $(natTerm index)) $span)
      returnTerms := returnTerms.push chunk
  if packedByteReturnNames.isNone && curveReturnNames.isEmpty then
    let payloadReturn ← if typedPayload.isSome then
        `({ name := $(stringTerm payloadReturnName), ty := $(← tyTerm payloadType), value := $canonicalPayload, span := $span : Noctium.Output })
      else
        `({ name := $(stringTerm payloadReturnName), ty := Noctium.Ty.native, value := (Noctium.Expr.cast Noctium.Ty.native $canonicalPayload), span := $span : Noctium.Output })
    returnTerms := returnTerms.push payloadReturn
  let compositeType ← `(Noctium.Types.CompositeType.structure $typeIdTerm)
  let physicalReturnNameTerms := physicalReturnNames.toArray.map stringTerm
  let packedByteFieldListTerm ← match packedByteLength, packedByteReturnNames with
    | some length, some names => do
      let fieldNameTerms := names.map stringTerm
      let fieldNames ← stringListTerm fieldNameTerms
      let chunkWidths ← natListTerm ((List.range ((length + 30) / 31)).reverse.map
        fun index => Noctium.bytesChunkWidth length index)
      let packedField ← `(Noctium.PackedBytesReturnField.mk 1 $(natTerm length) $fieldNames $chunkWidths)
      `([$packedField])
    | _, _ => `(([] : List Noctium.PackedBytesReturnField))
  let view ← `({ name := $(stringTerm labelName), environment := $environmentTerm, type := $compositeType, fields := [$physicalReturnNameTerms,*], packedBytesFields := $packedByteFieldListTerm : Noctium.ReturnView })
  pure {state with
    returns := state.returns ++ returnTerms.toList
    returnViews := state.returnViews.push view}

private def scalarDefault (payloadType : Ty) : CommandElabM (TSyntax `term) := do
  match payloadType with
  | .native => `(Noctium.Expr.native 0)
  | .bool => `(Noctium.Expr.bool Bool.false)
  | .uint maximum => `(Noctium.Expr.uint $(natTerm maximum) 0)
  | _ => throwError "scalar tagged return payload must be Native, Bool, or UInt"

private def elaborateEitherReturn (contractName : String) (label : TSyntax `ident)
    (isLeftName leftName rightName : TSyntax `ident) (statement : TSyntax `nlreturn)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let labelName := label.getId.toString
  let isLeftBindingName := isLeftName.getId.toString
  let leftBindingName := leftName.getId.toString
  let rightBindingName := rightName.getId.toString
  let some (.bool, isLeftExpression) := maybeReturnBinding state.env isLeftBindingName
    | throwErrorAt isLeftName "returnEither tag must reference a Bool binding"
  let some (leftType, leftExpression) := maybeReturnBinding state.env leftBindingName
    | throwErrorAt leftName "returnEither left value must reference a scalar binding"
  let some (rightType, rightExpression) := maybeReturnBinding state.env rightBindingName
    | throwErrorAt rightName "returnEither right value must reference a scalar binding"
  let typeId ← match Noctium.Types.Either.scalarTypeId contractName leftType rightType with
    | .ok value => pure value
    | .error message => throwErrorAt statement message
  let _environment ← match Noctium.Types.Either.scalarEnvironment typeId leftType rightType with
    | .ok value => pure value
    | .error message => throwErrorAt statement message
  let fieldTypes ← match Noctium.Types.Either.scalarFieldTypes leftType rightType with
    | .ok value => pure value
    | .error message => throwErrorAt statement message
  let typeIdTerm := stringTerm typeId
  let span ← spanTerm statement
  let mut fieldTerms := #[]
  for (fieldName, fieldTy) in fieldTypes do
    let fieldNameTerm := stringTerm fieldName
    let fieldType ← `(Noctium.Types.CompositeType.scalar $(← tyTerm fieldTy))
    fieldTerms := fieldTerms.push (← `({ name := $fieldNameTerm, type := $fieldType, span := $span : Noctium.Types.Field }))
  let structureTerm ← `({ id := $typeIdTerm, fields := [$fieldTerms,*], span := $span : Noctium.Types.StructDecl })
  let environmentTerm ← `({ structures := [$structureTerm] : Noctium.Types.CompositeEnv })
  let leftDefault ← scalarDefault leftType
  let rightDefault ← scalarDefault rightType
  let canonicalLeft ← `(Noctium.Expr.select $isLeftExpression $leftExpression $leftDefault)
  let canonicalRight ← `(Noctium.Expr.select $isLeftExpression $rightDefault $rightExpression)
  let isLeftReturnName := s!"{labelName}_is_left"
  let leftReturnName := s!"{labelName}_left"
  let rightReturnName := s!"{labelName}_right"
  for returnName in [isLeftReturnName, leftReturnName, rightReturnName] do
    if state.env.any (fun binding => binding.1 == returnName) then
      throwErrorAt label s!"structured return field '{returnName}' collides with an input or read binding"
  let isLeftReturn ← `({ name := $(stringTerm isLeftReturnName), ty := Noctium.Ty.native, value := (Noctium.Expr.cast Noctium.Ty.native $isLeftExpression), span := $span : Noctium.Output })
  let leftReturn ← `({ name := $(stringTerm leftReturnName), ty := Noctium.Ty.native, value := (Noctium.Expr.cast Noctium.Ty.native $canonicalLeft), span := $span : Noctium.Output })
  let rightReturn ← `({ name := $(stringTerm rightReturnName), ty := Noctium.Ty.native, value := (Noctium.Expr.cast Noctium.Ty.native $canonicalRight), span := $span : Noctium.Output })
  let compositeType ← `(Noctium.Types.CompositeType.structure $typeIdTerm)
  let view ← `({ name := $(stringTerm labelName), environment := $environmentTerm, type := $compositeType, fields := [$(stringTerm isLeftReturnName), $(stringTerm leftReturnName), $(stringTerm rightReturnName)] : Noctium.ReturnView })
  pure {state with
    returns := state.returns.push isLeftReturn |>.push leftReturn |>.push rightReturn
    returnViews := state.returnViews.push view}

private def returnCoin (state : EntryEffects) (label : TSyntax `ident) (span : TSyntax `term)
    (binding : CoinBinding) : CommandElabM EntryEffects := do
  let name := label.getId.toString
  if binding.discarded && binding.ownWhen.isNone then
    throwErrorAt label "coin '{name}' was discarded"
  let field := fun (part : String) => do
    let some (_, _, value) := state.env.find? (·.1 == s!"{name}_{part}")
      | throwErrorAt label "coin '{name}' is not in scope"
    pure value
  let coin : ShieldedCoinTerms := ⟨← field "nonce", ← field "color", ← field "value", .raw, .raw,
    .raw⟩
  let present ← binding.present.mapM fun present => do
    let some (_, _, value) := state.env.find? (·.1 == present)
      | throwErrorAt label "coin '{name}' is not in scope"
    pure value
  let state := if binding.ownWhen.isSome then state else state.dropUnused name
  shieldedReturn state label span coin present

namespace Frontend.Core.Internal

def elaborateReturns (contractName : String) (statements : Array (TSyntax `nlreturn))
    (info : CircuitInfo) (initial : EntryEffects)
    (allowNominalField : _root_.Bool := _root_.Bool.false) : CommandElabM EntryEffects := do
  let mut state := initial
  let mut labels : List String := []
  for statement in statements do
    state := {state with diagnostics := state.diagnostics ++ (← sourceAssertions statement.raw).toArray}
    match statement with
    | `(nlreturn| returnMaybe $label:ident as ($present:ident, $payload:ident)) => do
      if state.nominalFieldBindings.any (·.2.isSome) then
        throwErrorAt label "nominal Field values are only supported in scalar contract returns"
      let labelName := label.getId.toString
      if labels.contains labelName then
        throwErrorAt label "duplicate entry return label '{labelName}'"
      if state.env.any (fun binding => binding.1 == labelName) then
        throwErrorAt label "entry return label '{labelName}' collides with an input or read binding"
      state ← elaborateMaybeReturn contractName label present payload statement state
      labels := labelName :: labels
    | `(nlreturn| returnEither $label:ident as ($isLeft:ident, $left:ident, $right:ident)) => do
      if state.nominalFieldBindings.any (·.2.isSome) then
        throwErrorAt label "nominal Field values are only supported in scalar contract returns"
      let labelName := label.getId.toString
      if labels.contains labelName then
        throwErrorAt label "duplicate entry return label '{labelName}'"
      if state.env.any (fun binding => binding.1 == labelName) then
        throwErrorAt label "entry return label '{labelName}' collides with an input or read binding"
      state ← elaborateEitherReturn contractName label isLeft left right statement state
      labels := labelName :: labels
    | `(nlreturn| return $label:ident : $returnTy:nltype := $value:nlexpr) => do
      let labelName := label.getId.toString
      if labels.contains labelName then
        throwErrorAt label "duplicate entry return label '{labelName}'"
      if state.env.any (fun binding => binding.1 == labelName) then
        throwErrorAt label "entry return label '{labelName}' collides with an input or read binding"
      labels := labelName :: labels
      let sourceType ← readCircuitSourceType returnTy allowNominalField _root_.Bool.true
      let ty := sourceType.type
      let value ← checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings
        value sourceType state.nominalFieldBindings
      let span ← spanTerm statement
      state := {state with
        returns := state.returns.push (← `({
        name := $(stringTerm labelName), ty := $(← tyTerm ty), value := $value,
        span := $span : Noctium.Output }))
        returnContractRefs := match sourceType.contractRef with
          | some interface => state.returnContractRefs ++ [(labelName, interface)]
          | none => state.returnContractRefs
        returnNominalUInts := match sourceType.nominalUInt with
          | some nominalUInt => state.returnNominalUInts ++ [(labelName, nominalUInt)]
          | none => state.returnNominalUInts
        returnNominalFields := match sourceType.nominalField with
          | some nominalField => state.returnNominalFields ++ [(labelName, nominalField)]
          | none => state.returnNominalFields
      }
    | `(nlreturn| return $label:ident) => do
      let labelName := label.getId.toString
      if let some binding := state.coins.lookup labelName then
        if labels.contains labelName then
          throwErrorAt label "duplicate entry return label '{labelName}'"
        if info.aggregateOutputs.any (·.1 == labelName) then
          throwErrorAt label "'{labelName}' is both a coin and a circuit output. Rename one"
        labels := labelName :: labels
        state ← returnCoin state label (← spanTerm statement) binding
        continue
      let some (_, schema, sourceFields) := info.aggregateOutputs.find? (·.1 == labelName)
        | throwErrorAt label "unknown aggregate circuit output '{labelName}'"
      if sourceFields.any fun field => info.nominalFieldOutputs.any (·.1 == field) then
        throwErrorAt label "aggregate contract returns do not retain nominal Field output identity"
      if labels.contains labelName then
        throwErrorAt label "duplicate entry return label '{labelName}'"
      if state.env.any (fun binding => binding.1 == labelName) then
        throwErrorAt label "entry return label '{labelName}' collides with an input or read binding"
      labels := labelName :: labels
      let span ← spanTerm statement
      let mut fields := #[]
      for name in sourceFields do
        let some outputType := info.outputs.lookup name
          | throwErrorAt label "aggregate return field has no circuit output"
        unless outputType == .native || outputType == .opaqueBytes || outputType == .opaqueString do
          throwErrorAt label "aggregate return requires Native or opaque fields"
        let outputTypeTerm ← tyTerm outputType
        let (physical, nextLocal) := chooseBranchLocalName state.env state.usedLocalNames state.nextLocal
        let field := stringTerm physical
        let returnTerm ← `({
          name := $field
          ty := $outputTypeTerm
          value := @Noctium.Expr.ref $outputTypeTerm $(stringTerm name)
          span := $span : Noctium.Output })
        state := {
          state with
          nextLocal
          usedLocalNames := physical :: state.usedLocalNames
          returns := state.returns.push returnTerm
        }
        fields := fields.push field
      let view ← `({ $(mkIdent schema) with fields := [$fields,*] : Noctium.ReturnView })
      state := {state with returnViews := state.returnViews.push view}
    | _ => throwErrorAt statement "unsupported Noctium entry return"
  pure state

end Frontend.Core.Internal

end Noctium
