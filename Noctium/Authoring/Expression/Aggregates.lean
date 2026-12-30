import Noctium.Authoring.Expression.AggregatesOption
import Noctium.Authoring.Expression.AggregatesSequence
import Noctium.Frontend.Surface.SourceText

namespace Noctium.Authoring.Internal
open Lean Elab Command Surface
open Noctium.Helpers

private abbrev Source := Surface.Tree

private structure RecordShape where
  payload : Types.CompositeType
  declaration : Types.StructDecl
  layouts : List (String × Types.Layout)

private def recordShape (name : Ident) : ExprM RecordShape := do
  let (codec, _) ← selectedCodec name
  let .structure id := codec.payload
    | throwErrorAt name "record requires a nominal structure Payload codec"
  let compiled ← checkedPayloadLayout name codec.payload
  let .structure _ layouts := compiled.checked.value
    | throwErrorAt name "checked record Payload has a non-structure layout"
  let some declaration := compiled.environment.structures.find? (·.id == id)
    | throwErrorAt name "checked record Payload has no structure declaration"
  pure {payload := codec.payload, declaration, layouts}

private def initializers (declaration : Types.StructDecl) (fields : List (RecordField Source)) :
    ExprM (Option Source × List (Types.Field × Source)) := do
  let mut spread := none
  let mut found := []
  for (field, index) in fields.zipIdx do
    let some name := field.name
      | unless index == 0 do
          throwErrorAt field.site "record spread must appear once, before named fields"
        spread := some field.value
        continue
    let key := name.getId.toString
    if found.any (·.1.name == key) then throwErrorAt name s!"duplicate record field '{key}'"
    let some declared := declaration.fields.find? (·.name == key)
      | throwErrorAt name s!"unknown record field '{key}'"
    found := found ++ [(declared, field.value)]
  pure (spread, found)

private def lowerSpread (context : LowerContext) (site : Source) (payload : Types.CompositeType)
    (source : Source) : ExprM (List Statement × Lowered × Helpers.Term) := do
  let expected := ResultType.composite payload
  let value ← match ← lowerExpectedIterationRef context.env expected source with
    | some value => pure value
    | none => context.lower source none Bool.false
  unless value.type == expected do
    throwErrorAt source "record spread requires the same nominal Payload type"
  let (before, references) ← stageValues context site [value]
  let [reference] := references | throwErrorAt source "record spread value staging failed"
  pure (before, value, reference)

private def lowerField (context : LowerContext) (declared : Types.Field) (source : Source) :
    ExprM Lowered := do
  let expected := Helpers.resultTypeOfComposite declared.type
  let value ← context.lower source (some expected) Bool.false
  if let .scalar target := expected then return ← coerce source value target
  let sameBytes := match value.type, declared.type with
    | .scalar (.bytes actual), .bytes wanted => actual == wanted
    | _, _ => Bool.false
  unless value.type == expected || sameBytes do
    throwErrorAt source s!"record field '{declared.name}' has the wrong Payload type"
  pure value

private def lowerRecord (context : LowerContext) (site : Source) (codec : Ident)
    (fields : List (RecordField Source)) : ExprM Lowered := do
  let {payload, declaration, layouts} ← recordShape codec
  let (spread, initializers) ← initializers declaration fields
  let base ← spread.mapM (lowerSpread context site payload)
  let written ← initializers.mapM fun (declared, source) => lowerField context declared source
  let (before, references) ← stageValues context site written
  let supplied := (initializers.map (·.1.name)).zip (written.zip references)
  let fields ← layouts.mapM fun (key, layout) => do
    if let some (value, reference) := supplied.lookup key then return (key, layout, value, reference)
    let some (_, value, reference) := base
      | throwErrorAt site s!"missing record field '{key}'"
    pure (key, layout, ← lowerProjection site value (.field key), .project reference (.field key))
  let leaves ← fields.flatMapM fun (_, layout, value, reference) =>
    payloadLeaves site value layout reference
  let values := base.toList.map (·.2.1) ++ fields.map (·.2.2.1)
  let nominalUIntFields := fields.flatMap fun (key, _, value, _) =>
    prefixNominalUIntFields key (loweredNominalUIntFields value)
  pure {mergeLowered (.composite payload) (.composite payload leaves) values with
    before := (base.map (·.1)).getD [] ++ before, nominalUIntFields}

private def lowerDynamicElement (context : LowerContext) (site : Source) (value : Lowered)
    (index : Source) : ExprM Lowered := do
  let offset ← context.lower index none Bool.false
  let type ← match Helpers.indexResultType (← liftM (spanValue site)) value.type offset.type with
    | .ok type => pure type
    | .error diagnostic => throwErrorAt site diagnostic.message
  let (nominalUInt, nominalUIntFields) ← iterationIdentity site value type
  let project := fun term => namedUIntTerm nominalUInt (.index term offset.term)
  let result := mergeLowered type (project value.term) [value, offset]
  let result := {result with nominalUInt, nominalUIntFields, generatedValidity :=
    s!"checked vector index {sourceText index}" :: result.generatedValidity}
  if offset.before.isEmpty then return result
  let ordinal := (← get).nextLet
  modify fun state => {state with nextLet := ordinal + 1}
  let vector := s!"__noctium_index_vector_{ordinal}"
  pure {result with
    term := project (.ref vector)
    before := value.before ++ [.bind vector value.type value.term] ++ offset.before}

private def lowerElement (context : LowerContext) (site source index : Source) :
    ExprM Lowered := do
  let value ← context.lower source none Bool.false
  let some literal := index.numeral? | lowerDynamicElement context site value index
  let offset := literal.getNat
  match value.type with
  | .composite (.tuple _) => lowerProjection site value (.tupleIndex offset)
  | .composite (.vector _ _) => lowerProjection site value (.vectorIndex offset)
  | .composite (.bytes _) => lowerProjection site value (.byteIndex offset)
  | _ => throwErrorAt site "elementAt requires an aggregate tuple, vector or byte string"

private def lowerEnumMember (name variantName : Ident) : ExprM Lowered := do
  let (codec, _) ← selectedCodec name
  let members ← checkedFieldlessEnumMembers name codec.payload
  let some ordinal := members.findIdx? (· == variantName.getId.toString)
    | throwErrorAt variantName s!"unknown enum member '{variantName.getId}'"
  modify fun state => {state with requiresOutputViews := Bool.true}
  pure {type := .composite codec.payload, term := .composite codec.payload [.native ordinal]}

private def lowerEnumCast (context : LowerContext) (site : Source) (name : Ident)
    (source : Source) : ExprM Lowered := do
  let (codec, _) ← selectedCodec name
  let _ ← checkedFieldlessEnumMembers name codec.payload
  let value ← context.lower source none Bool.false
  if value.type == .composite codec.payload then return value
  let tag ← match value.type with
    | .scalar .native => pure value.term
    | .scalar (.uint _) => pure (.cast .native value.term)
    | .composite type@(.enumeration _) => do
      unless ← compactFieldlessEnumCompatible site codec.payload type do
        throwErrorAt site "enum casts require a Native or UInt value"
      pure (.project value.term .enumTag)
    | _ => throwErrorAt site "enum casts require a Native or UInt value"
  let result := mergeLowered (.composite codec.payload) (.composite codec.payload [tag]) [value]
  pure {result with
    generatedValidity := s!"checked enum cast {sourceText site}" :: result.generatedValidity}

private def lowerEnumDecode (context : LowerContext) (site : Source) (name : Ident)
    (source : Source) : ExprM Lowered := do
  let (codec, helper) ← selectedCodec name
  let members ← checkedFieldlessEnumMembers name codec.payload
  let value ← context.lower source none Bool.false
  let length := Wire.versionWidth + codec.frameBytes
  unless value.type == .scalar (.bytes length) do
    throwErrorAt site s!"deserialize(Payload {name.getId}, ...) requires Bytes {length}"
  let some width := Wire.scalarWidth (.uint (members.length - 1))
    | throwErrorAt name "invalid fieldless enum width"
  let raw := Helpers.Term.bytes (.deserialize (.bytes width) length) [value.term]
  let frame := if width == codec.frameBytes then raw
    else Helpers.Term.bytes (.encode (.bytes width) codec.frameBytes) [raw]
  let result := mergeLowered (.composite codec.payload) (.call (helper ++ "Decode") [frame]) [value]
  modify fun state => {state with requiresOutputViews := Bool.true}
  let note := s!"checked fieldless enum decode ({members.length} variants): {sourceText site}"
  pure {result with generatedValidity := note :: result.generatedValidity}

private def lowerCodec (context : LowerContext) (site : Source) (direction : CodecDirection)
    (name : Ident) (source : Source) : ExprM Lowered := do
  let (codec, helper) ← selectedCodec name
  let value ← context.lower source none Bool.false
  let bytes := ResultType.scalar (.bytes codec.frameBytes)
  match direction with
  | .encode =>
    unless value.type == .composite codec.payload do
      throwErrorAt site s!"encode requires the payload type of codec '{name.getId}'"
    pure (mergeLowered bytes (.call (helper ++ "Encode") [value.term]) [value])
  | .decode =>
    unless value.type == bytes do
      throwErrorAt site
        s!"decode requires Bytes {codec.frameBytes} for codec '{name.getId}'"
    let term := Helpers.Term.call (helper ++ "Decode") [value.term]
    let result := mergeLowered (.composite codec.payload) term [value]
    pure {result with
      generatedValidity := s!"checked wire decode {sourceText site}" :: result.generatedValidity}

def lowerAggregate (context : LowerContext) (site : Tree) :
    Aggregate Tree → ExprM Lowered
  | .branch side codec value => lowerBranch context site side codec value
  | .either tag left right => lowerEither context site tag left right
  | .present value => lowerPresent context site value
  | .absentScalar type => lowerAbsentScalar context.programName type
  | .absentNamed type => lowerAbsentNamed context.programName site type
  | .absentPayload codec => lowerAbsentPayload context.programName codec
  | .defaultScalar type => lowerDefaultScalar type
  | .defaultPayload codec => lowerDefaultPayload codec
  | .record codec fields => lowerRecord context site codec fields
  | .sequence kind items => lowerSequence context site kind items
  | .payloadVector codec items => lowerPayloadVector context site codec items
  | .slice value start stop => lowerSlice context site value start.getNat stop.getNat
  | .field value name => do
    lowerProjection site (← context.lower value none Bool.false) (.field name.getId.toString)
  | .element value index => lowerElement context site value index
  | .enumTag value => do lowerProjection site (← context.lower value none Bool.false) .enumTag
  | .enumMember codec variantName => lowerEnumMember codec variantName
  | .enumCast codec value => lowerEnumCast context site codec value
  | .enumDecode codec value => lowerEnumDecode context site codec value
  | .codec direction codec value => lowerCodec context site direction codec value

end Noctium.Authoring.Internal
