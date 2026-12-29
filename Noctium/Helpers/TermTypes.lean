import Noctium.Helpers.NameResolution

namespace Noctium.Helpers

open Noctium.Helpers.Internal

abbrev Environment := List (String × ResultType)
abbrev PartialEnvironment := List (String × Option ResultType)

structure TermInfo (Ty := ResultType) where
  ty : Ty
  nominalUInt : Option NominalUIntType := none
  nominalField : Option String := none
  calls : List DeclarationId := []
  effects : Effects := []
  guarded : Bool := false
  deriving Repr, Inhabited

private abbrev PartialTermInfo := TermInfo (Option ResultType)

private abbrev NominalUIntEnvironment := List (String × Option NominalUIntType)
private abbrev NominalFieldEnvironment := List (String × Option String)

structure Internal.NominalEnvironment where
  uints : NominalUIntEnvironment := []
  fields : NominalFieldEnvironment := []

def Internal.checkNominalUInt (span : SourceSpan)
    (expected actual : Option NominalUIntType) : Except Diagnostic Unit :=
  unless expected == actual do
    fail span "nominal UInt values require an explicit cast and must match the target type"

def Internal.namedUInt (span : SourceSpan) (name : String) (maximum : Nat) :
    Except Diagnostic NominalUIntType := do
  textMetadata name
  if name.isEmpty then fail span "nominal UInt identity is empty"
  liftError span (ScalarPolicy.validate (.uint maximum))
  pure {name, maximum}

private def signatureNominalUInt (span : SourceSpan) (name : Option String)
    (type : ResultType) : Except Diagnostic (Option NominalUIntType) := do
  let some name := name | return none
  let .scalar (.uint maximum) := type
    | fail span "nominal UInt identity requires a bounded UInt type"
  some <$> namedUInt span name maximum

def Internal.checkNominalField (span : SourceSpan) (expected actual : Option String) : Except Diagnostic Unit :=
  unless expected == actual do
    fail span "nominal Field values require an explicit cast and must match the target type"

def Internal.namedNominalField (span : SourceSpan) (name : String) : Except Diagnostic String := do
  textMetadata name
  unless validWitnessIdentifier name do fail span "invalid nominal Field identity"
  pure name

def Internal.combine {Ty : Type} (ty : Ty) (children : List (TermInfo Ty)) (effects : Effects := []) : TermInfo Ty :=
  {ty, calls := children.flatMap (·.calls), effects := (children.flatMap (·.effects) ++ effects).eraseDups, guarded := children.any (·.guarded)}

def Internal.partialSubtype (source : Option ResultType) (target : ResultType) : Bool :=
  match source with
  | none => true
  | some source => subtype source target

private def knownType (span : SourceSpan) : Option ResultType → Except Diagnostic ResultType
  | some ty => pure ty
  | none => fail span "unknown helper type cannot be used here"

private def partialCommonType (left right : Option ResultType) : Option (Option ResultType) :=
  match left, right with
  | none, right => some right
  | left, none => some left
  | some left, some right => (some ·) <$> commonType left right

def Internal.inferPartialTerm (fuel : Nat) (program : Program) (scope : Nat)
    (env : PartialEnvironment) (span : SourceSpan) (value : Term)
    (nominals : Option NominalEnvironment := none)
    (arithmeticCast : Option NominalUIntType := none) : Except Diagnostic PartialTermInfo :=
  match fuel with
  | 0 => resource span "type-analysis depth"
  | fuel + 1 => do
    match value with
    | .unit => pure {ty := some .unit}
    | .native number =>
      unless number < Field.modulus do fail span "noncanonical helper native constant"
      pure {ty := some (.scalar .native)}
    | .bool _ => pure {ty := some (.scalar .bool)}
    | .opaqueBytesEmpty => pure {ty := some (.scalar .opaqueBytes)}
    | .opaqueStringEmpty => pure {ty := some (.scalar .opaqueString)}
    | .uint maximum number =>
      liftError span (ScalarPolicy.validate (.uint maximum))
      unless number ≤ maximum do fail span "helper unsigned constant exceeds declared bound"
      pure {ty := some (.scalar (.uint maximum))}
    | .ref name =>
      let some ty := env.lookup name | fail span s!"unknown helper value '{name}'"
      pure {
        ty,
        nominalUInt := nominals.bind fun bindings => (bindings.uints.lookup name).join,
        nominalField := nominals.bind fun bindings => (bindings.fields.lookup name).join}
    | .binary op left right =>
      let left ← inferPartialTerm fuel program scope env span left nominals
      let right ← inferPartialTerm fuel program scope env span right nominals
      checkNominalUInt span left.nominalUInt right.nominalUInt
      checkNominalField span left.nominalField right.nominalField
      let lt ← scalar span (← knownType span left.ty)
      let rt ← scalar span (← knownType span right.ty)
      let result ← liftError span (ScalarPolicy.infer op lt.scalarKind rt.scalarKind)
      let ty ← match result with
        | .native => pure Ty.native
        | .bool => pure Ty.bool
        | .uint maximum => pure (Ty.uint maximum)
        | .bytes _ => fail span "byte strings do not support scalar arithmetic"
        | .opaqueBytes => fail span "OpaqueBytes do not support scalar arithmetic"
        | .jubjubScalar | .jubjubPoint =>
          fail span "Jubjub values require a qualified curve operation"
        | .foreign _ => fail span "foreign values require a qualified curve operation"
      if let some nominal := left.nominalUInt then
        unless ty == .uint nominal.maximum || arithmeticCast == some nominal do
          fail span "widening nominal UInt arithmetic requires a checked cast to its declared type"
      let info := combine (some (.scalar ty)) [left, right]
        (if op == .sub && lt != .native && rt != .native then [.fallibleCast] else [])
      pure {info with nominalUInt := left.nominalUInt, nominalField := left.nominalField}
    | .boolAnd left right | .boolOr left right | .boolXor left right =>
      let left ← inferPartialTerm fuel program scope env span left nominals
      let right ← inferPartialTerm fuel program scope env span right nominals
      unless left.ty == some (.scalar .bool) && right.ty == some (.scalar .bool) do
        fail span "eager Boolean operands require Bool"
      pure (combine (some (.scalar .bool)) [left, right])
    | .ult left right =>
      let left ← inferPartialTerm fuel program scope env span left nominals
      let right ← inferPartialTerm fuel program scope env span right nominals
      checkNominalUInt span left.nominalUInt right.nominalUInt
      match left.ty, right.ty with
      | some (.scalar (.uint _)), some (.scalar (.uint _)) =>
        pure (combine (some (.scalar .bool)) [left, right])
      | _, _ => fail span "order comparison requires UInt operands"
    | .eq left right =>
      let left ← inferPartialTerm fuel program scope env span left nominals
      let right ← inferPartialTerm fuel program scope env span right nominals
      checkNominalUInt span left.nominalUInt right.nominalUInt
      checkNominalField span left.nominalField right.nominalField
      match left.ty, right.ty with
      | some (.composite left), some (.composite right) =>
        discard (checkedAggregateEquality program span left right)
      | _, _ =>
        discard (common span (← scalar span (← knownType span left.ty))
          (← scalar span (← knownType span right.ty)))
      pure (combine (some (.scalar .bool)) [left, right])
    | .cast target value =>
      if target.isBytes then fail span "byte strings do not support scalar casts"
      liftError span (target.validate {poseidon2 := true})
      let value ← inferPartialTerm fuel program scope env span value nominals
      let source ← scalar span (← knownType span value.ty)
      if source.isBytes then fail span "byte strings do not support scalar casts"
      pure (combine (some (.scalar target)) [value] [.fallibleCast])
    | .castNominalUInt target value =>
      discard (namedUInt span target.name target.maximum)
      let value ← inferPartialTerm fuel program scope env span value nominals (some target)
      let source ← scalar span (← knownType span value.ty)
      if source.isBytes then fail span "byte strings do not support scalar casts"
      let info := combine (some (.scalar (.uint target.maximum))) [value] [.fallibleCast]
      pure {info with nominalUInt := nominals.map fun _ => target}
    | .castNominalField target value => do
      discard (namedNominalField span target)
      let value ← inferPartialTerm fuel program scope env span value nominals
      let source ← scalar span (← knownType span value.ty)
      unless source == .native do fail span "nominal Field cast requires Native"
      let info := combine (some (.scalar .native)) [value] [.fallibleCast]
      pure {info with nominalField := nominals.map fun _ => target}
    | .disclose _ value => inferPartialTerm fuel program scope env span value nominals
    | .select condition yes no =>
      let condition ← inferPartialTerm fuel program scope env span condition nominals
      unless condition.ty == some (.scalar .bool) do fail span "helper selector requires Bool"
      let yes ← inferPartialTerm fuel program scope env span yes nominals
      let no ← inferPartialTerm fuel program scope env span no nominals
      checkNominalUInt span yes.nominalUInt no.nominalUInt
      checkNominalField span yes.nominalField no.nominalField
      let ty ← common span (← scalar span (← knownType span yes.ty)) (← scalar span (← knownType span no.ty))
      pure {combine (some (.scalar ty)) [condition, yes, no] with
        nominalUInt := yes.nominalUInt, nominalField := yes.nominalField}
    | .ite condition yes no =>
      let condition ← inferPartialTerm fuel program scope env span condition nominals
      unless condition.ty == some (.scalar .bool) do fail span "helper condition requires Bool"
      let yes ← inferPartialTerm fuel program scope env span yes nominals
      let no ← inferPartialTerm fuel program scope env span no nominals
      checkNominalUInt span yes.nominalUInt no.nominalUInt
      checkNominalField span yes.nominalField no.nominalField
      let some ty := partialCommonType yes.ty no.ty
        | fail span "conditional branches require a common type"
      pure {combine ty [condition, yes, no] with guarded := true, nominalUInt := yes.nominalUInt, nominalField := yes.nominalField}
    | .andThen left right | .orElse left right =>
      let left ← inferPartialTerm fuel program scope env span left nominals
      let right ← inferPartialTerm fuel program scope env span right nominals
      unless left.ty == some (.scalar .bool) && right.ty == some (.scalar .bool) do
        fail span "short-circuit operands require Bool"
      pure {combine (some (.scalar .bool)) [left, right] with guarded := true}
    | .witness _ ty =>
      liftError span (ty.validate Capabilities.crypto)
      pure {ty := some (.scalar ty), effects := [.witness]}
    | .witnessCall _ name arguments =>
      let signature ← witnessSignature program name span
      let arguments ← arguments.mapM (fun value => inferPartialTerm fuel program scope env span value nominals)
      unless arguments.length == signature.parameters.length do fail span "typed witness argument arity mismatch"
      let useNominals := nominals.isSome && (!program.nominalUIntCells.isEmpty ||
        !program.nominalFieldCells.isEmpty ||
        !program.nominalUIntMaps.isEmpty ||
        !program.nominalFieldMapKeys.isEmpty ||
        !program.nominalFieldMapValues.isEmpty ||
        program.witnesses.any (fun signature =>
          signature.resultNominalField.isSome || signature.parameters.any (·.sourceNominalField.isSome)) ||
        program.declarations.any (fun decl =>
          !decl.nominalUIntParameters.isEmpty || decl.nominalUIntResult.isSome ||
          !decl.nominalFieldParameters.isEmpty || decl.nominalFieldResult.isSome))
      for (argument, parameter) in arguments.zip signature.parameters do
        unless partialSubtype argument.ty parameter.type do fail span "typed witness argument type mismatch"
        let expected ← if useNominals then signatureNominalUInt span parameter.sourceNominal parameter.type
          else pure none
        checkNominalUInt span expected argument.nominalUInt
        let expectedField ← if useNominals then pure (parameter.sourceNominalField)
          else pure none
        checkNominalField span expectedField argument.nominalField
      let nominalUInt ← if useNominals then signatureNominalUInt span signature.resultNominal signature.result
        else pure none
      let nominalField := if useNominals then signature.resultNominalField else none
      pure {combine (some signature.result) arguments [.witness] with nominalUInt, nominalField}
    | .poseidon2 domain left right =>
      unless domain < Field.modulus do fail span "noncanonical helper hash domain"
      let left ← inferPartialTerm fuel program scope env span left nominals
      let right ← inferPartialTerm fuel program scope env span right nominals
      checkNominalUInt span none left.nominalUInt
      checkNominalUInt span none right.nominalUInt
      checkNominalField span none left.nominalField
      checkNominalField span none right.nominalField
      unless partialSubtype left.ty (.scalar .native) && partialSubtype right.ty (.scalar .native) do
        fail span "helper hash arguments require Native"
      pure (combine (some (.scalar .native)) [left, right])
    | .curve operation arguments => do
      validateCurveArity span operation arguments
      if arguments.length > curveArgumentLimit ({} : Limits) operation then
        resource span "curve arguments"
      let (expected, result) := operation.signature
      unless arguments.length == expected.length do
        fail span s!"{operation.operationName} argument count mismatch"
      let values ← arguments.mapM (fun value => inferPartialTerm fuel program scope env span value nominals)
      for (value, expectedType) in values.zip expected do
        checkNominalUInt span none value.nominalUInt
        checkNominalField span none value.nominalField
        unless partialSubtype value.ty (.scalar expectedType) do
          fail span s!"{operation.operationName} argument type mismatch"
      pure (combine (some (.scalar result)) values
        (match operation with
          | .fromCoordinates | .foreignUnary (.inv _) | .foreignUnary (.x _) |
            .foreignUnary (.y _) | .foreignBinary (.fromCoordinates _) => [.fallibleCast]
          | _ => []))
    | .bytes32Literal bytes => do
      unless bytes.length == 32 && bytes.all (· ≤ 255) do
        fail span "Bytes32 literal must contain exactly 32 byte values"
      pure {ty := some (.scalar (.bytes 32))}
    | .foreignConstant kind encoding => do
      liftError span ((Ty.foreign kind).validate Capabilities.crypto)
      discard (Foreign.decodeValue kind encoding |>.mapError fun message => {span, message})
      pure {ty := some (.scalar (.foreign kind))}
    | .bytes operation arguments => do
      let (expected, result) ← (operation.signature arguments.length).mapError fun message =>
        {span, message}
      let values ← arguments.mapM (fun value => inferPartialTerm fuel program scope env span value nominals)
      for (value, expectedType) in values.zip expected do
        checkNominalUInt span none value.nominalUInt
        checkNominalField span none value.nominalField
        unless partialSubtype value.ty (.scalar expectedType) ||
            value.ty.any (operation.acceptsAggregateBytes expectedType) do
          fail span s!"{operation.operationName} argument type mismatch"
      pure (combine (some (.scalar result)) values
        (match operation with
          | .fromBytes .. | .decode .. | .deserialize .. => [.fallibleCast]
          | _ => []))
    | .bytesAt value index => do
      let value ← inferPartialTerm fuel program scope env span value nominals
      let .scalar (.bytes length) := (← knownType span value.ty)
        | fail span "byteAt requires a fixed byte-string value"
      unless index < length do
        fail span "byteAt index is outside the byte string"
      pure (combine (some (.scalar (.uint 255))) [value])
    | .call name arguments =>
      if (env.lookup name).isSome then fail span s!"helper '{name}' is hidden by a value binding"
      let arguments ← arguments.mapM (fun value => inferPartialTerm fuel program scope env span value nominals)
      let declaration ← resolveUncheckedPartial program scope name (arguments.map (·.ty)) span
      if nominals.isSome then
        for (argument, parameter) in arguments.zip declaration.parameters do
          checkNominalUInt span (declaration.nominalUIntParameters.lookup parameter.name) argument.nominalUInt
          checkNominalField span (declaration.nominalFieldParameters.lookup parameter.name) argument.nominalField
      let info := combine (some declaration.result) arguments
      let nominalUInt := nominals.bind fun _ => declaration.nominalUIntResult
      let nominalField := nominals.bind fun _ => declaration.nominalFieldResult
      pure {info with calls := declaration.id :: info.calls, nominalUInt, nominalField}
    | .composite type leaves => do
      let compiled ← checkedComposite program span type
      let values ← leaves.mapM (fun value => inferPartialTerm fuel program scope env span value nominals)
      let expected := sourceLeafTypes compiled.checked.value
      unless values.length == expected.length do fail span "aggregate source leaf count mismatch"
      for (value, expectedType) in values.zip expected do
        checkNominalUInt span none value.nominalUInt
        checkNominalField span none value.nominalField
        unless partialSubtype value.ty (.scalar expectedType) do
          fail span "aggregate source leaf type mismatch"
      pure (combine (some (resultTypeOfComposite type)) values)
    | .project value projection => do
      let parent ← inferPartialTerm fuel program scope env span value nominals
      let .composite type := (← knownType span parent.ty) | fail span "aggregate projection requires a composite value"
      let selected ← projectedType program.composites span type projection
      pure (combine (some (resultTypeOfComposite selected)) [parent])
    | .index value index => do
      let parent ← inferPartialTerm fuel program scope env span value nominals
      let index ← inferPartialTerm fuel program scope env span index nominals
      checkNominalUInt span none index.nominalUInt
      checkNominalField span none index.nominalField
      pure (combine (some (← indexResultType span (← knownType span parent.ty) (← knownType span index.ty))) [parent, index])
    | .effect kind _ result =>
      unless kind.impure do fail span "external helper effects require an external effect category"
      let result ← inferPartialTerm fuel program scope env span result nominals
      pure {combine result.ty [result] [kind] with
        nominalUInt := result.nominalUInt, nominalField := result.nominalField}
    | .at span value => inferPartialTerm fuel program scope env span value nominals

def Internal.inferTerm (fuel : Nat) (program : Program) (scope : Nat) (env : Environment)
    (span : SourceSpan) (value : Term) : Except Diagnostic TermInfo := do
  let info ← inferPartialTerm fuel program scope (env.map fun (name, ty) => (name, some ty)) span value
  let some ty := info.ty | fail span "unknown helper type in typed environment"
  pure {ty, calls := info.calls, effects := info.effects, guarded := info.guarded}

end Noctium.Helpers
