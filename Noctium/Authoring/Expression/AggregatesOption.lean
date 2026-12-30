import Noctium.Authoring.Expression.AggregatesParts

namespace Noctium.Authoring.Internal
open Lean Elab Command Surface
open Noctium.Helpers

private abbrev Source := Surface.Tree

private def zeroSourceLeaf (site : Syntax) : Ty → ExprM Helpers.Term
  | .native => pure (.native 0)
  | .bool => pure (.bool _root_.Bool.false)
  | .uint maximum => pure (.uint maximum 0)
  | type => throwErrorAt site s!"typed composite zero does not support source leaf type '{typeName type}'"

private def zeroScalarTerm (site : Syntax) (type : Ty) : ExprM Helpers.Term := do
  match type with
  | .native | .bool | .uint _ => zeroSourceLeaf site type
  | .bytes 32 => pure (.bytes32Literal (List.replicate 32 0))
  | .bytes length => do
    if length > maxByteLiteralLength then
      throwErrorAt site "byte default exceeds the materialization budget"
    pure (.bytes (.bytesLiteral length (List.replicate length 0)) [])
  | .opaqueBytes => pure .opaqueBytesEmpty
  | .opaqueString => pure .opaqueStringEmpty
  | .jubjubScalar => pure (.curve .scalarFromNative [.native 0])
  | .jubjubPoint => pure (.curve .fromCoordinates [.native 0, .native 1])
  | .foreign kind =>
    match kind with
    | .base _ | .scalar _ =>
      let encoding ← match Foreign.encodeField kind 0 with
        | .ok encoding => pure encoding
        | .error message => throwErrorAt site message
      pure (.foreignConstant kind encoding)
    | .point curve => pure (.foreignConstant kind (Foreign.identityEncoding curve))

private def zeroPayloadLeaves (site : Syntax) (compiled : Types.CompiledType) :
    ExprM (List Helpers.Term) :=
  (Helpers.sourceLeafTypes compiled.checked.value).mapM (zeroScalarTerm site)

private def declareStructure (site : Syntax) (label : String) (declaration : Types.StructDecl) :
    ExprM Types.CompositeType := do
  let state ← get
  let id := declaration.id
  if state.composites.enumerations.any (·.id == id) then
    throwErrorAt site s!"{label} type id '{id}' collides with an enum"
  let fields := fun (declaration : Types.StructDecl) =>
    declaration.fields.map fun field => (field.name, field.type)
  match state.composites.structures.find? (·.id == id) with
  | some existing =>
    unless fields existing == fields declaration do
      throwErrorAt site s!"{label} type id '{id}' collides with another structure"
  | none =>
    modify fun state => {state with composites := {
      state.composites with structures := state.composites.structures ++ [declaration]}}
  pure (.structure id)

private def compositeType (site : Syntax) (label id : String)
    (fields : List (String × Types.CompositeType)) : ExprM Types.CompositeType := do
  unless Types.validDeclId id do
    throwErrorAt site s!"generated {label} type id is invalid"
  declareStructure site label {id, fields := fields.map fun (name, type) => {name, type}}

private def scalarMaybeType (programName : String) (site : Syntax) (payload : Ty)
    (nominalUInt? : Option NominalUIntType) : ExprM Types.CompositeType := do
  let id ← match Types.Maybe.scalarTypeId programName payload nominalUInt? with
    | .ok value => pure value
    | .error message => throwErrorAt site message
  let environment ← match Types.Maybe.scalarEnvironment id payload with
    | .ok value => pure value
    | .error message => throwErrorAt site message
  let some declaration := environment.structures.head?
    | throwErrorAt site "scalar Maybe schema has no structure declaration"
  let _ ← declareStructure site "scalar Maybe" declaration
  pure (Types.Maybe.scalarType id)

private def maybeType (programName : String) (site : Syntax) (payload : Types.CompositeType)
    (compiled : Types.CompiledType) (nominalUInt? : Option NominalUIntType := none) :
    ExprM Types.CompositeType :=
  match payload with
  | .scalar .native => scalarMaybeType programName site .native nominalUInt?
  | .scalar .bool => scalarMaybeType programName site .bool nominalUInt?
  | .scalar (.uint maximum) => scalarMaybeType programName site (.uint maximum) nominalUInt?
  | _ => compositeType site "composite Maybe"
      s!"{programName}.MaybeComposite{hash compiled.fingerprint}"
      [("is_some", .scalar .bool), ("value", payload)]

private def scalarNominalFields (site : Syntax) (type : Ty)
    (nominalUInt? : Option NominalUIntType) :
    ExprM (List (List String × NominalUIntType)) := do
  match Types.Maybe.scalarNominalUIntFields type nominalUInt? with
  | .ok fields => pure fields
  | .error message => throwErrorAt site message

private def absent (programName : String) (site : Syntax) (payload : Types.CompositeType)
    (nominalUInt? : Option NominalUIntType := none)
    (nominalUIntFields : List (List String × NominalUIntType) := []) : ExprM Lowered := do
  let compiled ← checkedPayloadLayout site payload
  let type ← maybeType programName site payload compiled nominalUInt?
  let zeros ← zeroPayloadLeaves site compiled
  let term := Helpers.Term.composite type (.bool Bool.false :: zeros)
  pure {type := .composite type, term, nominalUIntFields}

def lowerAbsentScalar (programName : String) (type : TSyntax `nltype) : ExprM Lowered := do
  let source ← liftM (readSourceScalarType type)
  if source.nominalFieldName.isSome then
    throwErrorAt type "Maybe scalar payloads do not retain nominal Field identity"
  let payload := match source.type with
    | .bytes length => .bytes length
    | scalar => .scalar scalar
  let fields ← scalarNominalFields type source.type source.nominalUInt
  absent programName type payload source.nominalUInt fields

def lowerAbsentNamed (programName : String) (site : Syntax) (type : Ident) : ExprM Lowered := do
  if type.getId == `Unit then return ← absent programName site .unit
  lowerAbsentScalar programName (← `(nltype| $type:ident))

def lowerAbsentPayload (programName : String) (name : Ident) : ExprM Lowered := do
  let (codec, _) ← selectedCodec name
  absent programName name codec.payload

def lowerPresent (context : LowerContext) (site source : Source) : ExprM Lowered := do
  let value ← context.lower source none Bool.false
  if value.nominalField.isSome then
    throwErrorAt site "Maybe payloads do not retain nominal Field identity"
  let payload := value.layoutType
  let compiled ← checkedPayloadLayout site payload
  let type ← maybeType context.programName site payload compiled value.nominalUInt
  let nominalUIntFields ← match value.type with
    | .scalar type => scalarNominalFields site type value.nominalUInt
    | _ => pure (prefixNominalUIntFields "value" value.nominalUIntFields)
  let direct := match value.type with
    | .scalar type => !type.isBytes
    | _ => Bool.false
  if direct then
    let term := Helpers.Term.composite type [.bool Bool.true, value.rawUIntTerm value.term]
    return {mergeLowered (.composite type) term [value] with nominalUIntFields}
  let (before, terms) ← stageValues context site [value]
  let some staged := terms.head? | throwErrorAt site "some payload staging failed"
  let leaves ← payloadLeaves site value compiled.checked.value staged
  let term := Helpers.Term.composite type (.bool Bool.true :: leaves)
  pure {mergeLowered (.composite type) term [value] with before, nominalUIntFields}

private def branchTypes (name : Ident) (payload : Types.CompositeType) :
    ExprM (Types.CompositeType × Types.CompositeType) := do
  let message := "expected a checked Either Payload"
  let .structure id := payload | throwErrorAt name message
  let compiled ← checkedPayloadLayout name payload
  let some declaration := compiled.environment.structures.find? (·.id == id)
    | throwErrorAt name message
  let fields : List (String × Types.CompositeType) :=
    declaration.fields.map fun field => (field.name, field.type)
  match fields with
  | [("is_left", .scalar .bool), ("left", left), ("right", right)] => pure (left, right)
  | _ => throwErrorAt name message

def lowerBranch (context : LowerContext) (site : Source) (side : Side) (name : Ident)
    (source : Source) : ExprM Lowered := do
  let (codec, _) ← selectedCodec name
  let (left, right) ← branchTypes name codec.payload
  let (active, inactive) := match side with
    | .left => (left, right)
    | .right => (right, left)
  let value ← context.lower source (some (Helpers.resultTypeOfComposite active)) Bool.false
  let value ← match active with
    | .scalar target => coerce source value target
    | _ => do
      unless value.layoutType == active do
        throwErrorAt source "Either branch does not match the declared arm type"
      pure value
  let (before, references) ← stageValues context site [value]
  let [reference] := references | throwErrorAt source "Either branch staging failed"
  let layout ← checkedPayloadLayout source active
  let activeLeaves ← payloadLeaves source value layout.checked.value reference
  let inactiveLeaves ← zeroPayloadLeaves name (← checkedPayloadLayout name inactive)
  let leaves := match side with
    | .left => .bool Bool.true :: activeLeaves ++ inactiveLeaves
    | .right => .bool Bool.false :: inactiveLeaves ++ activeLeaves
  pure {mergeLowered (.composite codec.payload) (.composite codec.payload leaves) [value] with
    before}

def lowerEither (context : LowerContext) (site tagSource leftSource rightSource : Source) :
    ExprM Lowered := do
  let tag ← context.lower tagSource none Bool.false
  unless tag.type == .scalar .bool do throwErrorAt tagSource "Either tag requires Bool"
  let left ← context.lower leftSource none Bool.false
  let right ← context.lower rightSource none Bool.false
  if left.nominalField.isSome || right.nominalField.isSome then
    throwErrorAt site "Either payloads do not retain nominal Field identity"
  let leftCompiled ← checkedPayloadLayout site left.layoutType
  let rightCompiled ← checkedPayloadLayout site right.layoutType
  let zerosLeft ← zeroPayloadLeaves site leftCompiled
  let zerosRight ← zeroPayloadLeaves site rightCompiled
  let sized := fun (text : String) => s!"{text.length}:{text}"
  let fingerprint := sized leftCompiled.fingerprint ++ sized rightCompiled.fingerprint
  let type ← compositeType site "composite Either"
    s!"{context.programName}.EitherComposite{hash fingerprint}"
    [("is_left", .scalar .bool), ("left", left.layoutType), ("right", right.layoutType)]
  let (before, terms) ← stageValues context site [tag, left, right]
  let [tagTerm, leftTerm, rightTerm] := terms
    | throwErrorAt site "composite Either argument staging failed"
  let leftLeaves ← payloadLeaves site left leftCompiled.checked.value leftTerm
  let rightLeaves ← payloadLeaves site right rightCompiled.checked.value rightTerm
  unless leftLeaves.length == zerosLeft.length && rightLeaves.length == zerosRight.length do
    throwErrorAt site "composite Either payload leaf count mismatch"
  let selected := fun (yes no : List Helpers.Term) =>
    (yes.zip no).map fun (yes, no) => Helpers.Term.select tagTerm yes no
  let leaves := tagTerm :: selected leftLeaves zerosLeft ++ selected zerosRight rightLeaves
  pure {mergeLowered (.composite type) (.composite type leaves) [tag, left, right] with
    before
    nominalUIntFields := prefixNominalUIntFields "left" (loweredNominalUIntFields left) ++
      prefixNominalUIntFields "right" (loweredNominalUIntFields right)}

def lowerDefaultPayload (name : Ident) : ExprM Lowered := do
  let (codec, _) ← selectedCodec name
  let zeros ← zeroPayloadLeaves name (← checkedPayloadLayout name codec.payload)
  pure {type := Helpers.resultTypeOfComposite codec.payload, term := .composite codec.payload zeros}

def lowerDefaultScalar (target : TSyntax `nltype) : ExprM Lowered := do
  if let some name := nominalUIntTypeIdentifier target then
    if name.getId == `Unit then return {type := .unit, term := .unit}
  let source ← liftM (readSourceScalarType target)
  pure {
    type := .scalar source.type, term := namedUIntTerm source.nominalUInt (← zeroScalarTerm target source.type)
    nominalUInt := source.nominalUInt, nominalField := source.nominalFieldName}

end Noctium.Authoring.Internal
