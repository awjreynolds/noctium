import Noctium

open scoped Noctium

/--
@ +3:19...31
error: reserved refusal name 'missingKey', choose another assertion message
-/
#guard_msgs (positions := true) in
noctium_circuit reservedInCircuit where
  public a : UInt 8
  assert eq(a, 5), "missingKey"
end

/--
@ +3:19...30
error: reserved refusal name 'emptyList', choose another assertion message
-/
#guard_msgs (positions := true) in
noctium_witness_circuit reservedInWitness where
  public a : UInt 8
  assert eq(a, 5), "emptyList"
  output b : UInt 8 := a
end

/-- error: reserved refusal name 'counterUnderflow', choose another assertion message -/
#guard_msgs in
noctium_circuit reservedInExpression where
  public a : UInt 8
  output b : UInt 8 := assert(eq(a, 5), "counterUnderflow", a)
end

#guard_msgs in
noctium_circuit ordinaryName where
  public a : UInt 8
  assert eq(a, 5), "missing key"
end
