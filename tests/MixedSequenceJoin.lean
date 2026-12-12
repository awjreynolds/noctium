import Noctium.Frontend

open scoped Noctium
open Noctium

private def vectorWire : Helpers.Wire.Codec := {
  payload := .vector 2 (.scalar (.uint 255))
  frameBytes := 2
}

private def tupleWire : Helpers.Wire.Codec := {
  payload := .tuple [.scalar (.uint 255), .scalar (.uint 65535)]
  frameBytes := 3
}

noctium_witness vectorArm() : Payload vectorWire
noctium_witness tupleArm() : Payload tupleWire

noctium_witness_circuit selectMixed using vectorWire, tupleWire where
  public choice : Bool
  let selected := if choice then witness vectorArm() else witness tupleArm()
  output result := disclose(selected)
end

/-- error: conditional branches require a common type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectDifferentArity using vectorWire where
  public choice : Bool
  let selected := if choice then witness vectorArm() else tuple(uint(7))
  output result := disclose(selected)
end

/-- error: conditional branches require a common type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectIncomparableBounds using vectorWire where
  public choice : Bool
  public nibble : UInt 4
  public wide : UInt 16
  let selected := if choice then witness vectorArm() else tuple(nibble, wide)
  output result := disclose(selected)
end

noctium_witness_circuit orderedTupleBounds where
  public choice : Bool
  public small : UIntRange 7
  public wide : UIntRange 10
  let selected := if choice then tuple(wide, wide) else tuple(small, wide)
  output result := disclose(selected)
end

/-- error: conditional branches require a common type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectCrossedTupleBounds where
  public choice : Bool
  public small : UIntRange 7
  public wide : UIntRange 10
  let selected := if choice then tuple(small, wide) else tuple(wide, small)
  output result := disclose(selected)
end

/-- error: conditional branches require a common type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectMixedTupleFields where
  public choice : Bool
  public small : UIntRange 7
  public fieldValue : Native
  let selected := if choice then tuple(small, small) else tuple(small, fieldValue)
  output result := disclose(selected)
end

/-- error: eq aggregate operands must have compatible checked types -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectMixedTupleEquality where
  public small : UIntRange 7
  public fieldValue : Native
  output same : Bool := eq(tuple(small, fieldValue), tuple(small, small))
end

noctium_contract MixedSequenceJoin where
  entry choose uses selectMixed where
    return result
  end
end

namespace NominalSequenceJoin

noctium_uint_type Amount := UInt 8
noctium_uint_type Count := UInt 8

/-- error: eq aggregate operands must have compatible checked types -/
#guard_msgs in
noctium_witness_circuit rejectAliasedEquality where
  public amount : Amount
  public count : Count
  output same : Bool := eq(tuple(amount), tuple(count))
end

/-- error: conditional branches require the same nominal UInt fields -/
#guard_msgs in
noctium_witness_circuit rejectCrossedAliases where
  public choice : Bool
  public amount : Amount
  public count : Count
  let selected := if choice then tuple(amount, count) else tuple(count, amount)
  output result := disclose(selected)
end

noctium_witness_circuit preserveAlias where
  public choice : Bool
  public left : Amount
  public right : Amount
  let selected := if choice then tuple(left) else tuple(right)
  output result : Amount := elementAt(selected, 0)
end

end NominalSequenceJoin
