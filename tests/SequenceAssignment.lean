import Noctium.Frontend

open scoped Noctium
open Noctium

namespace SequenceAssignment

private def vectorWire : Helpers.Wire.Codec := {
  payload := .vector 2 (.scalar (.uint 255))
  frameBytes := 2
}

private def tupleWire : Helpers.Wire.Codec := {
  payload := .tuple [.scalar (.uint 255), .scalar (.uint 255)]
  frameBytes := 2
}

private def wideTuple : Helpers.Wire.Codec := {
  payload := .tuple [.scalar (.uint 255), .scalar (.uint 65535)]
  frameBytes := 3
}

private def fieldTuple : Helpers.Wire.Codec := {
  payload := .tuple [.scalar .native, .scalar .native]
  frameBytes := 64
}

private def boolTuple : Helpers.Wire.Codec := {
  payload := .tuple [.scalar (.uint 255), .scalar .bool]
  frameBytes := 2
}

private def shortTuple : Helpers.Wire.Codec := {
  payload := .tuple [.scalar (.uint 255)]
  frameBytes := 1
}

noctium_witness asVector(pair : Payload vectorWire) : Bool
noctium_witness asTuple(pair : Payload wideTuple) : Bool

noctium_witness_circuit forward using vectorWire, tupleWire, wideTuple where
  public left : Payload vectorWire
  public right : Payload tupleWire
  let pair : Payload wideTuple := left
  let items : Payload vectorWire := right
  assert eq(pair, items), "pair does not match items"
  output okTuple : Bool := disclose(witness asTuple(left))
  output okVector : Bool := disclose(witness asVector(right))
end

#guard (Witness.compile forward.__program
  "noctium.witness-circuit.SequenceAssignment.forward.v1").toOption.map
  (fun compiled => compiled.calls.map (·.name)) ==
    some ["SequenceAssignment.asTuple", "SequenceAssignment.asVector"]

noctium_witness firstArg() : Bool
noctium_witness secondArg() : Payload vectorWire
noctium_witness thirdArg() : Bool
noctium_witness callArgs(a : Bool, b : Payload wideTuple, c : Bool) : Bool

noctium_witness_circuit callbackOrder using vectorWire, wideTuple where
  output ok : Bool := disclose(witness callArgs(witness firstArg(), witness secondArg(), witness thirdArg()))
end

#guard (Witness.compile callbackOrder.__program
  "noctium.witness-circuit.SequenceAssignment.callbackOrder.v1").toOption.map
  (fun compiled => compiled.calls.map (·.name)) ==
    some ["SequenceAssignment.firstArg", "SequenceAssignment.secondArg",
      "SequenceAssignment.thirdArg", "SequenceAssignment.callArgs"]

/-- error: assignment requires a compatible Payload type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsNarrowing using vectorWire, wideTuple where
  public pair : Payload wideTuple
  let items : Payload vectorWire := pair
  output result := items
end

/-- error: assignment requires a compatible Payload type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsImplicitField using vectorWire, fieldTuple where
  public pair : Payload vectorWire
  let fields : Payload fieldTuple := pair
  output result := fields
end

/-- error: conditional branches require a common type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsImplicitFieldJoin using tupleWire, fieldTuple where
  public choose : Bool
  public pair : Payload tupleWire
  public fields : Payload fieldTuple
  output result := ite(choose, pair, fields)
end

/-- error: witness callback aggregate argument must use the declared Payload codec -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsBool using vectorWire, boolTuple where
  public pair : Payload boolTuple
  output result := disclose(witness asVector(pair))
end

/-- error: assignment requires a compatible Payload type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsLength using vectorWire, shortTuple where
  public pair : Payload shortTuple
  let items : Payload vectorWire := pair
  output result := items
end

private def readTuple : Helpers.Declaration := {
  id := ⟨0, 0⟩
  name := "readTuple"
  parameters := [⟨"pair", .native⟩]
  compositeParameters := [("pair", wideTuple.payload)]
  result := .scalar (.uint 65535)
  body := [.return (some (.project (.ref "pair") (.tupleIndex 1)))]
}

private def readVector : Helpers.Declaration := {
  id := ⟨0, 1⟩
  name := "readVector"
  parameters := [⟨"pair", .native⟩]
  compositeParameters := [("pair", vectorWire.payload)]
  result := .scalar (.uint 255)
  body := [.return (some (.project (.ref "pair") (.vectorIndex 0)))]
}

private def readers : Helpers.Program := {declarations := [readTuple, readVector]}

private def overloadedReaders : Helpers.Program := {
  declarations := [readVector, {readVector with
    id := ⟨0, 2⟩
    compositeParameters := [("pair", .vector 2 (.scalar .native))]
    result := .scalar .native}]
}

noctium_witness_circuit preservesOverload using tupleWire with overloadedReaders where
  public pair : Payload tupleWire
  output result : UInt 8 := invoke(readVector, [pair])
end

#guard (Witness.compile preservesOverload.__program
  "noctium.witness-circuit.SequenceAssignment.preservesOverload.v1").isOk

noctium_witness_circuit readBoth using vectorWire, tupleWire, wideTuple with readers where
  public left : Payload vectorWire
  public right : Payload tupleWire
  output second : UInt 16 := invoke(readTuple, [left])
  output first : UInt 8 := invoke(readVector, [right])
end

#guard (readBoth.run {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  [("left.0", .native 7), ("left.1", .native 255),
   ("right.0", .native 173), ("right.1", .native 31)]).toOption ==
    some [("result.second", .native 255), ("result.first", .native 173)]

noctium_witness nextPair() : Payload vectorWire

noctium_witness_circuit readOnce using vectorWire, wideTuple with readers where
  output value : UInt 16 := disclose(invoke(readTuple, [witness nextPair()]))
end

#guard (Witness.compile readOnce.__program
  "noctium.witness-circuit.SequenceAssignment.readOnce.v1").toOption.map
  (fun compiled => compiled.calls.map (·.name)) == some ["SequenceAssignment.nextPair"]

private def ambiguous : Helpers.Program := {
  declarations := [readTuple, {readVector with name := "readTuple"}]
}

/-- error: ambiguous helper overload 'readTuple' -/
#guard_msgs (substring := true) in
noctium_witness_circuit ambiguousCall using vectorWire, wideTuple with ambiguous where
  public pair : Payload vectorWire
  output result : UInt 16 := invoke(readTuple, [pair])
end

/-- error: no compatible helper overload 'readVector' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsHelperNarrowing using wideTuple, vectorWire with readers where
  public pair : Payload wideTuple
  output result : UInt 8 := invoke(readVector, [pair])
end

noctium_uint_type Amount := UInt 8

/-- error: Payload arguments cannot erase nominal UInt fields -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsNominalErasure using vectorWire with readers where
  public amount : Amount
  output result : UInt 8 := invoke(readVector, [tuple(amount, amount)])
end

/-- error: Payload arguments cannot erase nominal UInt fields -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsCallbackErasure using vectorWire where
  public amount : Amount
  output result : Bool := disclose(witness asVector(tuple(amount, amount)))
end

/-- error: Payload arguments cannot erase nominal UInt fields -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsConditionalErasure using vectorWire with readers where
  public flag : Bool
  public amount : Amount
  output result : UInt 8 := invoke(readVector, [ite(flag, tuple(amount, amount), tuple(amount, amount))])
end

/-- error: Payload arguments cannot erase nominal UInt fields -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsConditionalCallbackErasure using vectorWire where
  public flag : Bool
  public amount : Amount
  output result : Bool := disclose(witness asVector(ite(flag, tuple(amount, amount), tuple(amount, amount))))
end

/-- error: conditional branches require the same nominal UInt fields -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsUnequalLabels where
  public flag : Bool
  public amount : Amount
  public raw : UInt 8
  output result := ite(flag, tuple(amount, raw), tuple(raw, amount))
end

/-- error: Payload arguments cannot erase nominal UInt fields -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsPatternErasure using vectorWire with readers where
  public amount : Amount
  let pair : Payload vectorWire := tuple(amount, amount)
  let [x, y] := pair
  output result : UInt 8 := invoke(readVector, [tuple(y, y)])
end

noctium_witness_circuit nominalPattern using vectorWire where
  public amount : Amount
  public raw : UInt 8
  let pair : Payload vectorWire := tuple(raw, amount)
  let [[selected]] := tuple(slice(pair, 1, 2))
  let result : Amount := selected
  output preserved : Amount := result
end

#guard (Witness.compile nominalPattern.__program
  "noctium.witness-circuit.SequenceAssignment.nominalPattern.v1").isOk

end SequenceAssignment
