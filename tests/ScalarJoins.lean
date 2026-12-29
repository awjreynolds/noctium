import Noctium.Compile.Witness
import Noctium.Frontend
open Noctium
open scoped Noctium

-- UIntRange bounds are exclusive. The common maximum here is 9, not 15.
noctium_circuit ordinaryScalarJoins where
  public choice : Bool
  public small : UIntRange 7
  public large : UIntRange 10
  public fieldValue : Native
  output selected : UIntRange 10 := select(choice, small, large)
  output reversed : UIntRange 10 := ite(choice, large, small)
  output promoted : Native := select(choice, small, fieldValue)
  output equal : Bool := eq(large, small)
  output zero : Bool := eq(small, 0)
end

noctium_witness_circuit readableScalarJoins where
  public choice : Bool
  public small : UIntRange 7
  public large : UIntRange 10
  public fieldValue : Native
  output selected : UIntRange 10 := select(choice, large, small)
  output reversed : UIntRange 10 := ite(choice, small, large)
  output promoted : Native := select(choice, fieldValue, small)
  output equal : Bool := eq(small, large)
  output zero : Bool := eq(0, small)
end

private def ctx : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
}

private def inputs (choice : _root_.Bool) : EvalEnv := [
  ("choice", .bool choice), ("small", .uint 6 6),
  ("large", .uint 9 9), ("fieldValue", .native 42)]

#guard [Bool.true, Bool.false].all fun choice =>
  match ordinaryScalarJoins.run ctx (inputs choice) with
  | .ok values => values == [
      ("selected", .uint 9 (if choice then 6 else 9)),
      ("reversed", .uint 9 (if choice then 9 else 6)),
      ("promoted", .native (if choice then 6 else 42)),
      ("equal", .bool Bool.false), ("zero", .bool Bool.false)]
  | _ => Bool.false

#guard match Witness.compile readableScalarJoins.__program
    "noctium.witness-circuit.readableScalarJoins.v1" with
  | .ok compiled => [Bool.true, Bool.false].all fun choice =>
    match compiled.circuit.run ctx (inputs choice) with
    | .ok values => values == [
        ("selected", .uint 9 (if choice then 9 else 6)),
        ("reversed", .uint 9 (if choice then 6 else 9)),
        ("promoted", .native (if choice then 42 else 6)),
        ("equal", .bool Bool.false), ("zero", .bool Bool.false)]
    | _ => Bool.false
  | _ => Bool.false

/-- error: Noctium expression type mismatch. Cannot combine Bool and UIntRange 7. -/
#guard_msgs in
noctium_circuit ordinaryBoolMismatch where
  output selected : Bool := select(true, true, uint(6))
end

/-- error: readable witness expression type mismatch -/
#guard_msgs in
noctium_witness_circuit readableBoolMismatch where
  output selected : Bool := select(true, uint(6), true)
end

/-- error: unsigned width exceeds target maximum -/
#guard_msgs in
noctium_circuit ordinaryExcessiveJoin where
  public large : UInt 249
  output selected : UInt 248 := select(true, uint(6), large)
end

/-- error: unsigned width exceeds target maximum -/
#guard_msgs in
noctium_witness_circuit readableExcessiveJoin where
  public large : UInt 249
  output selected : UInt 248 := select(true, large, uint(6))
end

-- Source declarations reject excessive bounds before elaborating a join.
-- Exercise the shared frontend check independently of those declarations.
/-- error: invalid scalar join -/
#guard_msgs in
run_cmd do
  let site ← `(nlexpr| select(true, uint(6), uint(9)))
  discard <| sourceScalarJoin "invalid scalar join" (Surface.readTree site) (.uint 6) (.uint (ScalarPolicy.maxUint + 1))

-- A bare numeral compared with UInt still has to fit the unsigned domain.
/--
error: the literal 452312848583266388373324160190187140051835877600158453279131187530910662656 exceeds every UInt; use cast(Native, 452312848583266388373324160190187140051835877600158453279131187530910662656)
-/
#guard_msgs in
noctium_circuit ordinaryOversizedLiteral where
  public amount : UInt 248
  output same : Bool := eq(amount, 452312848583266388373324160190187140051835877600158453279131187530910662656)
end

/--
error: the literal 452312848583266388373324160190187140051835877600158453279131187530910662656 exceeds every UInt; use cast(Native, 452312848583266388373324160190187140051835877600158453279131187530910662656)
-/
#guard_msgs in
noctium_witness_circuit readableOversizedLiteral where
  public amount : UInt 248
  output same : Bool := eq(452312848583266388373324160190187140051835877600158453279131187530910662656, amount)
end

/-- error: mixed Field and UInt equality requires an explicit Field cast -/
#guard_msgs in
noctium_circuit ordinaryFieldFirst where
  public fieldValue : Native
  public amount : UInt 8
  output same : Bool := eq(fieldValue, amount)
end

/-- error: mixed Field and UInt equality requires an explicit Field cast -/
#guard_msgs in
noctium_circuit ordinaryUIntFirst where
  public fieldValue : Native
  public amount : UInt 8
  output same : Bool := eq(amount, fieldValue)
end

/-- error: mixed Field and UInt equality requires an explicit Field cast -/
#guard_msgs in
noctium_witness_circuit readableFieldFirst where
  public fieldValue : Native
  public amount : UInt 8
  output same : Bool := eq(fieldValue, amount)
end

/-- error: mixed Field and UInt equality requires an explicit Field cast -/
#guard_msgs in
noctium_witness_circuit readableUIntFirst where
  public fieldValue : Native
  public amount : UInt 8
  output same : Bool := eq(amount, fieldValue)
end

/-- error: mixed Field and UInt conditional arms require an explicit Field cast -/
#guard_msgs in
noctium_circuit ordinaryMixedConditional where
  public fieldValue : Native
  public amount : UInt 8
  output selected : Native := ite(true, amount, fieldValue)
end
