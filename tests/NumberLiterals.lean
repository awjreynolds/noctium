import Noctium.Frontend

/-! A number literal has type UInt, with its own value as the maximum. It is Native only beside a
Native operand or where a Native value is needed. So arithmetic between a UInt and a literal keeps
its bound: an underflow is refused by the circuit and an oversized product by the compiler. -/

open Noctium
open scoped Noctium

noctium_circuit ordinaryLiterals where
  public balance : UInt 64
  public x : Native
  public flag : Bool
  output spentUInt : UInt 64 := sub(balance, 1)
  output chosen : UInt 8 := select(flag, 200, 7)
  output lazyChosen : UInt 8 := ite(flag, 7, 200)
  output fieldChosen : Native := select(flag, x, 7)
  output shifted : Native := sub(x, 1)
  output isNine : Bool := eq(balance, 9)
  output isFieldNine : Bool := eq(9, x)
  output bound : Native := let one := 1 in add(balance, one)
  output largest : Native :=
    52435875175126190479447740508185965837690552500527637822603658699938581184512
end

noctium_witness_circuit readableLiterals where
  public balance : UInt 64
  public x : Native
  public flag : Bool
  output spentUInt : UInt 64 := sub(balance, 1)
  output chosen : UInt 8 := select(flag, 200, 7)
  output lazyChosen : UInt 8 := if flag then 7 else 200
  output fieldChosen : Native := select(flag, x, 7)
  output shifted : Native := sub(x, 1)
  output isNine : Bool := eq(balance, 9)
  output isFieldNine : Bool := eq(9, x)
  output bound : Native := let one := 1 in add(balance, one)
  output largest : Native :=
    52435875175126190479447740508185965837690552500527637822603658699938581184512
end

noctium_circuit ordinarySpend where
  public balance : UInt 64
  output spent : Native := sub(balance, 1)
end

noctium_witness_circuit readableSpend where
  public balance : UInt 64
  output spent : Native := sub(balance, 1)
end

private def ctx : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
}

private def inputs (balance x : Nat) (flag : _root_.Bool) : EvalEnv :=
  [("balance", .uint (2 ^ 64 - 1) balance), ("x", .native x), ("flag", .bool flag)]

#guard match ordinaryLiterals.run ctx (inputs 9 0 Bool.true) with
  | .ok values => values == [
      ("spentUInt", .uint (2 ^ 64 - 1) 8),
      ("chosen", .uint 255 200), ("lazyChosen", .uint 255 7), ("fieldChosen", .native 0),
      ("shifted", .native (Field.modulus - 1)), ("isNine", .bool Bool.true),
      ("isFieldNine", .bool Bool.false), ("bound", .native 10),
      ("largest", .native (Field.modulus - 1))]
  | .error _ => Bool.false

/-- A run that stops at the checked subtraction. -/
private def underflows (result : Except String EvalEnv) : _root_.Bool :=
  match result with
  | .ok _ => Bool.false
  | .error message => (message.splitOn "underflow").length > 1

private def balanceOf (balance : Nat) : EvalEnv := [("balance", .uint (2 ^ 64 - 1) balance)]

/-! At a Native target the subtraction is checked too. Before, a balance of 0 gave the field
modulus minus 1. -/

#guard underflows (ordinarySpend.run ctx (balanceOf 0))
#guard match ordinarySpend.run ctx (balanceOf 1) with
  | .ok values => values == [("spent", .native 0)]
  | .error _ => Bool.false

#guard match Witness.compile readableSpend.__program "noctium.witness-circuit.readableSpend.v1" with
  | .error _ => Bool.false
  | .ok compiled => underflows (compiled.circuit.run ctx (balanceOf 0)) &&
    match compiled.circuit.run ctx (balanceOf 1) with
    | .ok values => values == [("result", .native 0)]
    | .error _ => Bool.false

#guard match Witness.compile readableLiterals.__program
    "noctium.witness-circuit.readableLiterals.v1" with
  | .error _ => Bool.false
  | .ok compiled =>
    underflows (compiled.circuit.run ctx (inputs 0 0 Bool.true)) &&
    match compiled.circuit.run ctx (inputs 9 0 Bool.false) with
    | .ok values => values == [
        ("result.spentUInt", .native 8),
        ("result.chosen", .native 7), ("result.lazyChosen", .native 200),
        ("result.fieldChosen", .native 7), ("result.shifted", .native (Field.modulus - 1)),
        ("result.isNine", .native 1), ("result.isFieldNine", .native 0),
        ("result.bound", .native 10), ("result.largest", .native (Field.modulus - 1))]
    | .error _ => Bool.false

/-! Without the bound, the first cast gave 487 for a = 52435…81185, and the second gave 4 for
a = 5. -/

/-- error: unsigned type exceeds target maximum -/
#guard_msgs in
noctium_circuit productPastTheBound where
  public a : UInt 248
  output r : UInt 248 := cast(UInt 248, mul(a, 1000))
end

/-- error: unsigned type exceeds target maximum -/
#guard_msgs in
noctium_witness_circuit readableProductPastTheBound where
  public a : UInt 248
  output r : UInt 248 := cast(UInt 248, mul(a, 1000))
end

/--
error: the literal 52435875175126190479447740508185965837690552500527637822603658699938581184512 exceeds every UInt; use cast(Native, 52435875175126190479447740508185965837690552500527637822603658699938581184512)
-/
#guard_msgs in
noctium_circuit sumWithMinusOne where
  public a : UInt 8
  output r : UInt 8 := cast(UInt 8, add(a,
    52435875175126190479447740508185965837690552500527637822603658699938581184512))
end

/--
error: the literal 52435875175126190479447740508185965837690552500527637822603658699938581184512 exceeds every UInt; use cast(Native, 52435875175126190479447740508185965837690552500527637822603658699938581184512)
-/
#guard_msgs in
noctium_witness_circuit readableSumWithMinusOne where
  public a : UInt 8
  output r : UInt 8 := cast(UInt 8, add(a,
    52435875175126190479447740508185965837690552500527637822603658699938581184512))
end

/-- error: unsigned constant exceeds its type -/
#guard_msgs in
noctium_circuit literalPastTheCast where
  output r : UInt 8 := cast(UInt 8, 256)
end

/-- error: unsigned constant exceeds its type -/
#guard_msgs in
noctium_witness_circuit readableLiteralPastTheCast where
  output r : UInt 8 := cast(UInt 8, 256)
end

/-- error: Native literal is not canonical -/
#guard_msgs in
noctium_circuit literalPastTheField where
  output r : Native :=
    52435875175126190479447740508185965837690552500527637822603658699938581184513
end

/-- error: Native literal is not canonical -/
#guard_msgs in
noctium_witness_circuit readableLiteralPastTheField where
  output r : Native :=
    52435875175126190479447740508185965837690552500527637822603658699938581184513
end

/-! The author of a cast to an alias names the type, so the literal takes its representation. -/

noctium_field_type FieldId := Field
noctium_uint_type Amount := UInt 8

noctium_circuit aliasLiterals where
  public id : FieldId
  public flag : Bool
  public amount : Amount
  output five : FieldId := cast(FieldId, 5)
  output more : Amount := add(amount, cast(Amount, 1))
  output largest : Amount := cast(Amount, 255)
  output isZero : Bool := eq(id, cast(FieldId, 0))
  output chosen : FieldId := select(flag, id, cast(FieldId, 0))
end

-- The readable form has no equality or choice for a Field alias, and a circuit returns one alias.
noctium_witness_circuit readableFieldAliasLiteral where
  output five : FieldId := cast(FieldId, 5)
end

noctium_witness_circuit readableUIntAliasLiteral where
  public amount : Amount
  output more : Amount := add(amount, cast(Amount, 1))
end

private def aliasOutputs (circuit : Circuit) (inputs : EvalEnv) : List Value :=
  match circuit.run ctx inputs with
  | .ok outputs => outputs.map (·.2)
  | .error _ => []

#guard aliasOutputs aliasLiterals
    [("id", .native 4), ("flag", .bool Bool.false), ("amount", .uint 255 6)] ==
  [.native 5, .uint 255 7, .uint 255 255, .bool Bool.false, .native 0]
#guard aliasOutputs readableFieldAliasLiteral [] == [.native 5]
#guard aliasOutputs readableUIntAliasLiteral [("amount", .uint 255 6)] == [.uint 255 7]

/-- error: unsigned constant exceeds its type -/
#guard_msgs in
noctium_circuit literalPastTheAlias where
  output r : Amount := cast(Amount, 256)
end

/-- error: unsigned constant exceeds its type -/
#guard_msgs in
noctium_witness_circuit readableLiteralPastTheAlias where
  output r : Amount := cast(Amount, 256)
end

/-- error: Native literal is not canonical -/
#guard_msgs in
noctium_circuit literalPastTheFieldAlias where
  output r : FieldId :=
    cast(FieldId, 52435875175126190479447740508185965837690552500527637822603658699938581184513)
end

/-! A literal inside an aggregate keeps the type of its value. When two aggregates then differ, the
message names both types and gives the cast. Compact 0.36.1 refuses the same programs. -/

/-- error: conditional branches require a common type, found Maybe(UIntRange 6) and Maybe(UIntRange 10); a literal has the smallest type for its value; use cast(UInt 4, 5) -/
#guard_msgs in
noctium_witness_circuit untypedMaybe where
  public flag : Bool
  output r := if flag then some(5) else some(9)
end

/-- error: conditional branches require a common type, found Maybe(Native) and Maybe(UIntRange 1); a literal has the smallest type for its value; use cast(Native, 0) -/
#guard_msgs in
noctium_witness_circuit untypedMaybeBesideNative where
  public flag : Bool
  public x : Native
  output r := if flag then some(x) else some(0)
end

/-- error: eq aggregate operands must have compatible checked types, found vector of 2 Native and vector of 2 UIntRange 4; a literal has the smallest type for its value; use cast(Native, 1) -/
#guard_msgs in
noctium_witness_circuit untypedVector where
  public x : Native
  output r : Bool := eq(vector(x, x), vector(1, 3))
end

/-- error: vector elements have no common type, found Maybe(Native) and Maybe(UIntRange 1); a literal has the smallest type for its value; use cast(Native, 0) -/
#guard_msgs in
noctium_witness_circuit untypedElement where
  public x : Native
  output r := vector(some(x), some(0))
end

/-- error: conditional branches require a common type, found tuple(UIntRange 256, Native) and tuple(UIntRange 1, UIntRange 1); a literal has the smallest type for its value; use cast(Native, 0) -/
#guard_msgs in
noctium_witness_circuit untypedTuple where
  public flag : Bool
  public a : UInt 8
  public x : Native
  output r := if flag then tuple(a, x) else tuple(0, 0)
end

-- The messages lead to accepted programs, and equal widths need no cast.
noctium_witness_circuit typedAggregates where
  public flag : Bool
  public x : Native
  output first := if flag then some(cast(UInt 4, 5)) else some(cast(UInt 4, 9))
  output second := if flag then some(x) else some(cast(Native, 0))
  output third := vector(some(x), some(cast(Native, 0)))
  output fourth := if flag then vector(1, 2) else vector(3, 4)
end

noctium_circuit literalBalanceInputs where
end

noctium_contract LiteralBalance where
  cell balance : UInt 64
  entry spend uses literalBalanceInputs where
    read balance as current
    write balance := sub(current, 1)
  end
end

/-- Spend one from a stored balance and give the cells after it. -/
private def spendFrom (balance : Nat) : Except String EvalEnv := do
  let [spend] := LiteralBalance.entrypoints | throw "expected one entry"
  let (_, state) ← spend.run ctx [] {cells := [("balance", .uint (2 ^ 64 - 1) balance)]}
  pure state.cells

#guard match spendFrom 5 with
  | .ok cells => cells == [("balance", .uint (2 ^ 64 - 1) 4)]
  | .error _ => Bool.false
#guard underflows (spendFrom 0)
