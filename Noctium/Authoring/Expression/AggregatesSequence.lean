import Noctium.Authoring.Expression.AggregatesParts

namespace Noctium.Authoring.Internal
open Lean Elab Command Surface
open Noctium.Helpers

private def sequenceItems (site : Syntax) (type : ResultType) (source : Helpers.Term)
    (start : Nat := 0) (stop? : Option Nat := none)
    (nominalUIntFields : List (List String × NominalUIntType) := []) : ExprM (List Lowered) :=
  let count (length : Nat) : ExprM Nat := do
    let stop := stop?.getD length
    unless start ≤ stop && stop ≤ length do
      throwErrorAt site "slice requires start ≤ stop ≤ sequence length"
    if stop - start > Types.defaultLimits.maxExpandedNodes then
      throwErrorAt site "sequence projection exceeds the materialization budget"
    pure (stop - start)
  match type with
  | .unit => do
    let _ ← count 0
    pure []
  | .composite (.tuple types) => do
    let length ← count types.length
    ((types.drop start).take length).zipIdx.mapM fun (type, index) => do
      let childType := Helpers.resultTypeOfComposite type
      let (nominalUInt, fields) := selectNominalUIntFields nominalUIntFields
        (toString (start + index)) childType
      let term := .project source (.tupleIndex (start + index))
      pure {type := childType, term, nominalUInt := nominalUInt, nominalUIntFields := fields}
  | .composite (.vector length type) => do
    (List.range (← count length)).mapM fun index => do
      let childType := Helpers.resultTypeOfComposite type
      let (nominalUInt, fields) := selectNominalUIntFields nominalUIntFields
        (toString (start + index)) childType
      let term := .project source (.vectorIndex (start + index))
      pure {type := childType, term, nominalUInt := nominalUInt, nominalUIntFields := fields}
  | .composite (.bytes length) => do
    pure ((List.range (← count length)).map fun index =>
      {type := .scalar (.uint 255), term := .project source (.byteIndex (start + index))})
  | .scalar (.bytes length) => do
    pure ((List.range (← count length)).map fun index =>
      {type := .scalar (.uint 255), term := .bytesAt source (start + index)})
  | _ => throwErrorAt site "expected a tuple, vector, fixed Bytes or Unit"

private def checkedSequenceTerm (site : Syntax) (payload : Types.CompositeType)
    (fields : List Lowered) : ExprM Helpers.Term := do
  let compiled ← checkedPayloadLayout site payload
  let layouts ← match compiled.checked.value with
    | .tuple layouts => pure layouts
    | .vector length element => pure (List.replicate length element)
    | _ => throwErrorAt site "checked sequence layout mismatch"
  unless fields.length == layouts.length do
    throwErrorAt site "checked sequence length mismatch"
  let leaves ← (fields.zip layouts).flatMapM fun (value, layout) =>
    payloadLeaves site value layout value.term
  pure (.composite payload leaves)

private def vectorPayload (site : Syntax) (codecName : Option (TSyntax `ident))
    (items : List (TSyntax `nlexpr × Types.CompositeType)) : ExprM Types.CompositeType := do
  match codecName with
  | some name =>
    let (codec, _) ← selectedCodec name
    let .vector length element := codec.payload
      | throwErrorAt name "vector requires a fixed vector Payload codec"
    unless items.length == length do
      throwErrorAt site "vector element count does not match its declared length"
    unless items.all (·.2.isSubtype element) do
      throwErrorAt site "vector element has an incompatible declared type"
    pure codec.payload
  | none =>
    let first :: rest := items
      | throwErrorAt site "empty vector construction requires a fixed vector Payload codec"
    let (_, element) ← rest.foldlM (fun (source, common) next => do
      let some joined := common.leastUpperBound? next.2
        | refuseTypes site "vector elements have no common type" (source, common) next
      pure (next.1, joined)) first
    pure (.vector items.length element)

private def byteSegments (site : Syntax) (spread : _root_.Bool) (value : Lowered) :
    ExprM (List (Nat × Helpers.Term)) := do
  if spread then
    if let .scalar (.bytes length) := value.type then
      return if length == 0 then [] else [(length, value.term)]
  let items ← if spread then sequenceItems site value.type value.term else pure [value]
  items.mapM fun item => do
    let .scalar (.uint maximum) := item.type
      | throwErrorAt site "packBytes element requires an unsigned type within UInt8"
    unless maximum ≤ 255 do
      throwErrorAt site "packBytes element requires an unsigned type within UInt8"
    pure (1, .bytes (.encode (.uint maximum) 1) [item.term])

private def joinByteSegments : List (Nat × Helpers.Term) → Nat × Helpers.Term
  | [] => (0, .bytes (.bytesLiteral 0 []) [])
  | [part] => part
  | first :: second :: rest =>
    let parts := first :: second :: rest
    let half := parts.length / 2
    let (leftLength, left) := joinByteSegments (parts.take half)
    let (rightLength, right) := joinByteSegments (parts.drop half)
    (leftLength + rightLength, .bytes (.concatBytes leftLength rightLength) [left, right])
termination_by parts => parts.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

private abbrev Source := TSyntax `nlexpr
private abbrev Placed := _root_.Bool × Source × Lowered

private def packed (values : List Placed) : ExprM (Nat × Helpers.Term) := do
  let mut parts := []
  let mut length := 0
  for (spread, source, value) in values do
    let segments ← byteSegments source spread value
    length := length + (segments.map Prod.fst).sum
    if length > maxByteSequenceOperationLength then
      throwErrorAt source "packBytes exceeds the fixed byte-string length limit"
    parts := segments :: parts
  pure (length, (joinByteSegments parts.reverse.flatten).2)

private def spreadOut (values : List Placed) : ExprM (List (Source × Lowered)) := do
  let mut parts := []
  let mut size := 1
  for (spread, source, value) in values do
    let fields ← if spread then
        sequenceItems source value.type value.term 0 none value.nominalUIntFields
      else pure [value]
    size := size + fields.length
    if size > Types.defaultLimits.maxLayoutNodes then
      throwErrorAt source "tuple construction exceeds the layout node limit"
    parts := fields.map (source, ·) :: parts
  pure parts.reverse.flatten

private def stageItems (context : LowerContext) (site : Source)
    (items : List (SequenceItem Source)) :
    ExprM (List Statement × List Placed × List Lowered) := do
  let values ← items.mapM fun item => context.lower item.value none Bool.false
  if values.any (·.nominalField.isSome) then
    throwErrorAt site "aggregate values do not retain nominal Field identity"
  let (before, references) ← stageValues context site values
  modify fun state => {state with requiresOutputViews := Bool.true}
  let placed := ((items.zip values).zip references).map fun ((item, value), reference) =>
    (item.spread, item.value, {value with term := reference})
  pure (before, placed, values)

private def assemble (context : LowerContext) (site : Source)
    (items : List (SequenceItem Source))
    (payload : List (Source × Types.CompositeType) → ExprM Types.CompositeType) :
    ExprM Lowered := do
  let (before, placed, values) ← stageItems context site items
  let fields ← spreadOut placed
  let payload ← payload (fields.map fun (source, value) => (source, value.layoutType))
  let fields := fields.map (·.2)
  let term ← checkedSequenceTerm site payload fields
  pure {mergeLowered (.composite payload) term values with
    before, nominalUIntFields := indexedNominalUIntFields fields}

def lowerSequence (context : LowerContext) (site : TSyntax `nlexpr) (kind : SequenceKind)
    (items : List (SequenceItem (TSyntax `nlexpr))) : ExprM Lowered := do
  match kind with
  | .tuple => assemble context site items fun fields => pure (.tuple (fields.map (·.2)))
  | .vector => assemble context site items (vectorPayload site none)
  | .packed =>
    let (before, placed, values) ← stageItems context site items
    let (length, term) ← packed placed
    pure {mergeLowered (.scalar (.bytes length)) term values with before}

def lowerPayloadVector (context : LowerContext) (site : TSyntax `nlexpr) (codec : Ident)
    (items : List (SequenceItem (TSyntax `nlexpr))) : ExprM Lowered :=
  assemble context site items (vectorPayload site (some codec))

def lowerSlice (context : LowerContext) (site source : TSyntax `nlexpr) (start stop : Nat) :
    ExprM Lowered := do
  let value ← context.lower source none Bool.false
  let length := stop - start
  modify fun state => {state with requiresOutputViews := Bool.true}
  if let .scalar (.bytes width) := value.type then
    return ← sliceBytes site value width start stop
  let (before, references) ← stageValues context site [value]
  let [reference] := references | throwErrorAt site "sequence slice staging failed"
  let fields ← sequenceItems site value.type reference start (some stop) value.nominalUIntFields
  if let .composite (.bytes _) := value.type then
    let segments ← fields.flatMapM (byteSegments site Bool.false)
    return {value with
      type := .scalar (.bytes length), term := (joinByteSegments segments).2, before}
  let payload := match value.type with
    | .composite (.vector _ element) => Types.CompositeType.vector length element
    | _ => .tuple (fields.map Lowered.layoutType)
  let term ← checkedSequenceTerm site payload fields
  pure {value with
    type := .composite payload, term, before, nominalUIntFields := indexedNominalUIntFields fields}

end Noctium.Authoring.Internal
