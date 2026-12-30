import Noctium.Compile.Witness
import Noctium.Frontend
open scoped Noctium

noctium_witness iterationSeed() : Native
noctium_witness iterationBytes() : Bytes 2
noctium_witness iterationVisit(item : UInt 8) : Native
noctium_witness iterationEmptyMapVisit() : Bool

private def emptyTupleIterationWire : Noctium.Helpers.Wire.Codec := {
  payload := .tuple []
  frameBytes := 0
}

private def emptyNativeVectorIterationWire : Noctium.Helpers.Wire.Codec := {
  payload := .vector 0 (.scalar .native)
  frameBytes := 0
}

private def bytePair : Noctium.Helpers.Wire.Codec := {
  payload := .vector 2 (.scalar (.uint 255))
  frameBytes := 2
}

noctium_witness iterationEmptyTuple() : Payload emptyTupleIterationWire
noctium_witness acceptEmptyNativeVector(values : Payload emptyNativeVectorIterationWire) : Native
noctium_witness pairLeftItems() : Payload bytePair
noctium_witness pairRightItems() : Payload bytePair
noctium_witness pairVisit(left : UInt 8, right : UInt 8) : Native

noctium_witness_circuit readableIteration where
  public offset : Native
  let sum : Native := fold(witness iterationSeed(),
    [map([witness iterationBytes()], fun item => witness iterationVisit(item))],
    fun acc value => add(add(acc, value), offset))
  output result : Native := disclose(sum)
end

#guard
  let compiled := Noctium.Witness.compile readableIteration.__program
    "noctium.witness-circuit.readableIteration.v1"
  (compiled.toOption.map (fun source => source.calls.map (·.name))) ==
    some ["iterationSeed", "iterationBytes", "iterationVisit", "iterationVisit"]

noctium_witness_circuit emptyNativeMap using emptyTupleIterationWire,
    emptyNativeVectorIterationWire where
  let mapped := map([witness iterationEmptyTuple()], fun item => do
    let alias := item
    let aliasAgain := alias
    return if true then aliasAgain else cast(Native, 0)
  end)
  output result : Native := disclose(
    witness acceptEmptyNativeVector(slice(mapped, 0, 0)))
end

#guard
  let compiled := Noctium.Witness.compile emptyNativeMap.__program
    "noctium.witness-circuit.emptyNativeMap.v1"
  compiled.toOption.map (fun source => source.calls.map (·.name)) ==
    some ["iterationEmptyTuple", "acceptEmptyNativeVector"]

noctium_control emptyNativeMapHost from emptyNativeMap.__program
  entry "noctium.witness-circuit.emptyNativeMap.v1"

/-- error: conditional branches require a common type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsIncompatibleSiblingArms where
  output mapped := map([tuple()], fun item => if true then 0 else true)
end

noctium_witness_circuit emptyNativeMapStatement using emptyTupleIterationWire,
    emptyNativeVectorIterationWire where
  let mapped := map([witness iterationEmptyTuple(), witness iterationEmptyTuple()],
      fun leftItem rightItem => do
    let yesAlias := leftItem
    let noAlias := rightItem
    return if true then yesAlias else noAlias
  end)
  let forwarded := mapped
  output result : Native := disclose(witness acceptEmptyNativeVector(forwarded))
end

#guard
  let compiled := Noctium.Witness.compile emptyNativeMapStatement.__program
    "noctium.witness-circuit.emptyNativeMapStatement.v1"
  compiled.toOption.map (fun source => source.calls.map (·.name)) ==
    some ["iterationEmptyTuple", "iterationEmptyTuple", "acceptEmptyNativeVector"]

noctium_witness_circuit emptyMapTupleEquality using emptyTupleIterationWire where
  public chooseItem : Bool
  let mapped := map([witness iterationEmptyTuple()], fun item => do
    assert witness iterationEmptyMapVisit(), "check failed: witness iterationEmptyMapVisit()"
    return if chooseItem then item else item
  end)
  output result : Bool := disclose(mapped == tuple())
end

#guard
  let compiled := Noctium.Witness.compile emptyMapTupleEquality.__program
    "noctium.witness-circuit.emptyMapTupleEquality.v1"
  compiled.toOption.map (fun source => source.calls.map (·.name)) ==
    some ["iterationEmptyTuple"]

/-- error: empty map has no element type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsEmptyTupleShapeEscape using emptyTupleIterationWire,
    emptyNativeVectorIterationWire where
  public chooseItem : Bool
  let mapped := map([witness iterationEmptyTuple()], fun item =>
    if chooseItem then item else item)
  assert mapped == tuple(), "check failed: mapped == tuple()"
  let forwarded := slice(mapped, 0, 0)
  output result : Native := disclose(witness acceptEmptyNativeVector(forwarded))
end

noctium_witness_circuit infersEmptyMapFromElse where
  output mapped := map([tuple()], fun item => (if true then item else 0))
end

#guard (Noctium.Witness.compile infersEmptyMapFromElse.__program
  "noctium.witness-circuit.infersEmptyMapFromElse.v1").isOk

noctium_witness_circuit infersEmptyMapFromThen where
  output mapped := map([tuple()], fun item => if true then 0 else item)
end

#guard (Noctium.Witness.compile infersEmptyMapFromThen.__program
  "noctium.witness-circuit.infersEmptyMapFromThen.v1").isOk

noctium_witness_circuit emptyNativeMapBranch using emptyTupleIterationWire,
    emptyNativeVectorIterationWire where
  public active : Bool
  if active then
    let mapped := (map([witness iterationEmptyTuple()], fun item => item))
    let forwarded := (mapped)
    let received := witness acceptEmptyNativeVector(forwarded)
    assert received == 41, "received must be 41"
  end
  output result : Native := 0
end

/-- error: cannot infer the type of empty tuple item 'item'. Use a typed binding or loop annotation -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsShadowedEmptyNativeMap using emptyTupleIterationWire,
    emptyNativeVectorIterationWire where
  output result : Native := disclose(
    let mapped := map([witness iterationEmptyTuple()], fun item => item) in
    let forwarded := mapped in
    let forwarded := default(Payload emptyNativeVectorIterationWire) in
      witness acceptEmptyNativeVector(forwarded))
end

/-- error: cannot infer the type of empty tuple item 'item'. Use a typed binding or loop annotation -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsEmptyNativeMapWithoutContext using emptyTupleIterationWire where
  let mapped := map([witness iterationEmptyTuple()], fun item => item)
  output result : Native := disclose(0)
end

/-- error: cannot infer the type of empty tuple item 'item'. Use a typed binding or loop annotation -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsEmptyMapConditionalArithmetic using emptyTupleIterationWire,
    emptyNativeVectorIterationWire where
  output result : Native := disclose(witness acceptEmptyNativeVector(
    map([witness iterationEmptyTuple()], fun item =>
      if true then add(item, item) else add(item, item))))
end

noctium_witness_circuit twoProviderMap using bytePair where
  let mapped := map([witness pairLeftItems(), witness pairRightItems()],
    fun left right => witness pairVisit(left, right))
  let sum := fold(cast(Native, 0), [mapped], fun acc value => add(acc, value))
  output result : Native := disclose(sum)
end

#guard
  let compiled := Noctium.Witness.compile twoProviderMap.__program
    "noctium.witness-circuit.twoProviderMap.v1"
  compiled.toOption.map (fun source => source.calls.map (·.name)) ==
    some ["pairLeftItems", "pairRightItems", "pairVisit", "pairVisit"]

noctium_contract ReadableIteration where
  cell total : Native
  entry update uses readableIteration where
    write total := result
    return updated : Native := result
  end
  entry emptyIdentity uses emptyNativeMap where
    return mapped : Native := result
  end
  entry emptyTupleEquality uses emptyMapTupleEquality where
    return empty : Bool := result
  end
  entry twoProviderMap uses twoProviderMap where
    write total := result
    return sum : Native := result
  end
end

/-- undisclosed private parameter 'data' -/
#guard_msgs (substring := true) in
noctium_witness_circuit uncheckedIteration where
  private data : Bytes 2
  output leaked : Native := fold(cast(Native, 0), [data], fun acc value => add(acc, value))
end

noctium_witness_circuit decodedIteration using bytePair where
  public frame : Bytes 2
  let values := decode(bytePair, frame)
  let bumped := let offset := 1 in map([values], fun value => add(value, offset))
  output mapped := bumped
  output sum : Native := fold(cast(Native, 0), [bumped], fun acc value => add(acc, value))
end

noctium_witness blockItems(seed : Native) : Payload bytePair
noctium_witness blockOffset(seed : Native) : Native

noctium_witness_circuit blockIteration using bytePair where
  public seed : Native
  let items := witness blockItems(seed)
  let offset := witness blockOffset(add(seed, 1))
  let mapped := map([items], fun item => do
    let widened := cast(Native, item)
    let adjusted := add(widened, offset)
    assert boolNot(adjusted == 999), "check failed: boolNot(adjusted == 999)"
    return adjusted
  end)
  let sum : Native := fold(cast(Native, 0), [mapped], fun acc value => do
    let next := add(acc, value)
    assert boolNot(next == 85), "check failed: boolNot(next == 85)"
    return next
  end)
  output first : Native := disclose(elementAt(mapped, 0))
  output second : Native := disclose(elementAt(mapped, 1))
  output total : Native := disclose(sum)
end

noctium_contract ReadableIterationBlock where
  entry run uses blockIteration where
    return mappedFirst : Native := first
    return mappedSecond : Native := second
    return sum : Native := total
  end
end

/-- error: readable witness expression type mismatch -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsNonBooleanStep where
  output mapped := map([vector(1)], fun item => do
    assert item, "item must hold"
    return item
  end)
end

noctium_witness visitFlag(flag : Bool) : Native

/-- error: empty tuple item 'item' has multiple inferred types. Use a typed binding -/
#guard_msgs in
noctium_witness_circuit conflictingEmptyViews using emptyTupleIterationWire where
  let mapped := map([witness iterationEmptyTuple()], fun item => do
    let first := witness iterationVisit(item)
    let second := witness visitFlag(item)
    return add(item, item)
  end)
  output result : Bool := mapped == tuple()
end

noctium_witness_circuit groupedMapReturn where
  output mapped := map([tuple()], fun item => do
    let a := item
    return (if true then a else 0)
  end)
end

#guard (Noctium.Witness.compile groupedMapReturn.__program
  "noctium.witness-circuit.groupedMapReturn.v1").isOk
