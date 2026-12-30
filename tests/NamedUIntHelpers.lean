import Noctium.Compiler
import Noctium.Verification.ReuseEvaluator

open Noctium Lean
open scoped Noctium

noctium_uint_type Amount := UInt 8
noctium_uint_type Price := UInt 8

noctium_function keepAmount(x : Amount) : Amount where
  return x
end

noctium_witness_circuit plainSum where
  public a : Amount
  public b : Amount
  public result : Amount
  assert eq(add(a, b), result), "sum"
end

noctium_witness_circuit linkedSum with keepAmount where
  public a : Amount
  public b : Amount
  public result : Amount
  assert eq(add(a, b), result), "sum"
end

noctium_witness_circuit plainDifference where
  public a : Amount
  public b : Amount
  public result : Amount
  assert eq(sub(a, b), result), "difference"
end

noctium_witness_circuit linkedDifference with keepAmount where
  public a : Amount
  public b : Amount
  public result : Amount
  assert eq(sub(a, b), result), "difference"
end

noctium_witness_circuit plainProduct where
  public a : Amount
  public b : Amount
  public result : Amount
  assert eq(mul(a, b), result), "product"
end

noctium_witness_circuit linkedProduct with keepAmount where
  public a : Amount
  public b : Amount
  public result : Amount
  assert eq(mul(a, b), result), "product"
end

noctium_witness_circuit plainZero where
  public a : Amount
  assert eq(a, cast(Amount, 0)), "zero"
end

noctium_witness_circuit linkedZero with keepAmount where
  public a : Amount
  assert eq(a, cast(Amount, 0)), "zero"
end

noctium_witness_circuit plainOrder where
  public a : Amount
  assert a < cast(Amount, 1), "below one"
end

noctium_witness_circuit linkedOrder with keepAmount where
  public a : Amount
  assert a < cast(Amount, 1), "below one"
end

noctium_witness_circuit plainBranch where
  public a : Amount
  if eq(a, cast(Amount, 0)) then
    assert false, "zero"
  end
end

noctium_witness_circuit linkedBranch with keepAmount where
  public a : Amount
  if eq(a, cast(Amount, 0)) then
    assert false, "zero"
  end
end

noctium_witness_circuit plainArm where
  public a : Amount
  assert eq(ite(true, let x := cast(Amount, 1) in x, a), a), "one"
end

noctium_witness_circuit linkedArm with keepAmount where
  public a : Amount
  assert eq(ite(true, let x := cast(Amount, 1) in x, a), a), "one"
end

noctium_witness_circuit plainNarrow where
  public wide : UInt 16
  public a : Amount
  assert eq(a, cast(Amount, wide)), "narrow"
end

noctium_witness_circuit linkedNarrow with keepAmount where
  public wide : UInt 16
  public a : Amount
  assert eq(a, keepAmount(cast(Amount, wide))), "narrow"
end

noctium_witness_circuit plainRange where
  public wide : UInt 16
  public observed : UInt 16
  assert eq(cast(UInt 16, cast(Amount, wide)), observed), "range"
end

noctium_witness_circuit linkedRange with keepAmount where
  public wide : UInt 16
  public observed : UInt 16
  assert eq(cast(UInt 16, keepAmount(cast(Amount, wide))), observed), "range"
end

noctium_witness_circuit linkedReturn with keepAmount where
  public a : Amount
  public p : Price
  output result : Amount := disclose(keepAmount(add(a, cast(Amount, p))))
end

/-- error: nominal UInt arithmetic requires matching nominal operands (Amount and Price) -/
#guard_msgs in
noctium_witness_circuit plainMix where
  public a : Amount
  public p : Price
  output result : Amount := add(a, p)
end

/-- error: eq nominal UInt operands must have the same nominal type (Amount and Price) -/
#guard_msgs in
noctium_witness_circuit linkedMix with keepAmount where
  public a : Amount
  public p : Price
  assert eq(a, p), "mixed"
end

private def ctx : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

private def checkRows (c : Circuit) (cases : List (List Nat × _root_.Bool)) : Except String Unit := do
  let program ← (Backend.Zkir.lowerCircuit c).mapError (·.message)
  let rows ← program.getObjValAs? (Array Json) "instructions"
  for (values, expected) in cases do
    let inputs ← (c.inputs.zip values).mapM fun (input, value) => do
      let .uint maximum := input.ty | throw "expected UInt input"
      pure (input.name, Value.uint maximum value)
    let machine : Verification.ReuseEvaluator.Machine := {publicStream := values}
    let source := (c.run ctx inputs).isOk
    let emitted := (machine.run rows.toList).isOk
    unless source == expected && emitted == expected do
      throw s!"{c.name} at {values}: expected {expected}, source {source}, ZKIR {emitted}"

private def edges := [0, 1, 255, 256]

private def arithmeticCases (test : Nat → Nat → Nat → _root_.Bool) :=
  edges.flatMap fun a => edges.flatMap fun b => edges.map fun r =>
    ([a, b, r], a < 256 && b < 256 && r < 256 && test a b r)

run_cmd do
  for (circuits, cases) in [
      ([plainSum, linkedSum], arithmeticCases fun a b r => a + b == r),
      ([plainDifference, linkedDifference], arithmeticCases fun a b r => a == b + r),
      ([plainProduct, linkedProduct], arithmeticCases fun a b r => a * b == r),
      ([plainZero, linkedZero], edges.map fun a => ([a], a == 0)),
      ([plainOrder, linkedOrder], edges.map fun a => ([a], a == 0)),
      ([plainBranch, linkedBranch], edges.map fun a => ([a], a != 0 && a < 256)),
      ([plainArm, linkedArm], edges.map fun a => ([a], a == 1)),
      ([plainRange, linkedRange], edges.flatMap fun w =>
        edges.map fun o => ([w, o], w < 256 && w == o)),
      ([plainNarrow, linkedNarrow], edges.flatMap fun w =>
        edges.map fun a => ([w, a], w < 256 && w == a))] do
    for c in circuits do
      if let .error message := checkRows c cases then throwError message
      logInfo m!"passed {cases.length} source and ZKIR cases for {c.name}"

private def checkLostRange (c : Circuit) : Except String Unit := do
  let program ← (Backend.Zkir.lowerCircuit c).mapError (·.message)
  let rows ← program.getObjValAs? (Array Json) "instructions"
  let machine : Verification.ReuseEvaluator.Machine := {publicStream := [256, 256]}
  let .error index := machine.run rows.toList
    | throw s!"{c.name}: accepted an out-of-range cast"
  unless (rows[index]?.bind Backend.RangeDedup.key?).map Prod.snd == some 8 do
    throw s!"{c.name}: instruction {index} is not the cast bound"
  let faulty := rows.toList.eraseIdx index
  unless (machine.run faulty).isOk do
    throw s!"{c.name}: removing the cast bound must change acceptance at [256, 256]"

run_cmd do
  for c in [plainRange, linkedRange] do
    if let .error message := checkLostRange c then throwError message
    logInfo m!"{c.name} detects the missing 8-bit check at [256, 256]"
