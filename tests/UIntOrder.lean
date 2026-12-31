import Noctium.Compiler
import Noctium.Verification.ReuseEvaluator

open Noctium Lean
open scoped Noctium

namespace UIntOrder

noctium_circuit strict where
  public a : UInt 8
  public b : UInt 16
  assert a < b, "expected a smaller left operand"
end

noctium_circuit inclusive where
  public a : UInt 8
  public b : UInt 16
  assert a <= b, "upper limit exceeded"
end

noctium_circuit descending where
  public a : UInt 8
  public b : UInt 16
  assert a > b, "expected a larger left operand"
end

noctium_circuit lowerBound where
  public a : UInt 8
  public b : UInt 16
  assert a >= b, "lower limit missed"
end

noctium_witness_circuit ordered where
  public a : UInt 8
  public b : UInt 16
  assert a <= b, "witness limit exceeded"
  assert b >= a, "reversed witness limit missed"
  output direction : Bool := disclose(a < b)
end

noctium_contract Limits where
  cell maximum : UInt 16
  constructor(initial : UInt 16) where initialize maximum := initial end
  entry check uses strict where
    read maximum as bound
    assert b <= bound, "ledger limit exceeded"
  end
end

noctium_uint_type Amount := UInt 8
noctium_uint_type Count := UInt 8

noctium_circuit nominal where
  public a : Amount
  public b : Amount
  assert a < b, "amount must increase"
end

/-- error: order comparison requires UInt operands -/
#guard_msgs in
noctium_circuit unorderedField where
  public x : Native
  assert x < 1, "field comparison"
end

/-- error: order comparison requires UInt operands -/
#guard_msgs in
noctium_witness_circuit unorderedBool where
  public x : Bool
  assert x >= false, "boolean comparison"
end

/-- error: order comparison requires matching nominal UInt operands -/
#guard_msgs in
noctium_circuit mixedNames where
  public x : Amount
  public y : Count
  assert x <= y, "different units"
end

/-- error: order comparison requires matching nominal UInt operands (UIntOrder.Amount and UIntOrder.Count) -/
#guard_msgs in
noctium_witness_circuit mixedWitnessNames where
  public x : Amount
  public y : Count
  assert x > y, "different units"
end

noctium_witness_circuit namedOrder where
  public a : Amount
  public b : Amount
  assert a < b, "amount must increase"
end

private def orderEntry := "noctium.witness-circuit.UIntOrder.namedOrder.v1"

private def crossedOrder : Helpers.Program := {
  namedOrder.__program with
  declarations := namedOrder.__program.declarations.map fun declaration =>
    {declaration with nominalUIntParameters := declaration.nominalUIntParameters.map (
      fun (name, type) => (name, if name == "b" then Count.nominalType else type))}
}

#guard (Witness.compile namedOrder.__program orderEntry).isOk

#guard match Witness.compile crossedOrder orderEntry with
  | .error issue => issue.message ==
      "nominal UInt values require an explicit cast and must match the target type"
  | .ok _ => _root_.Bool.false

private def ctx : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

private def sourceAccepts (c : Circuit) (a b : Nat) : _root_.Bool :=
  (c.run ctx [("a", .uint 255 a), ("b", .uint 65535 b)]).isOk

private def rows (c : Circuit) : Except String (List Json) := do
  let program ← (Backend.Zkir.lowerCircuit c).mapError (·.message)
  return (← program.getObjValAs? (Array Json) "instructions").toList

private def checkOrder (c : Circuit) (expected : Nat → Nat → _root_.Bool) : Except String Unit := do
  let instructions ← rows c
  let tests := instructions.filter fun row => (row.getObjVal? "op").toOption == some (.str "less_than")
  unless tests.length == 1 && (tests.head?.bind fun row =>
      (row.getObjValAs? Nat "bits").toOption) == some 16 do
    throw s!"{c.name} must compare at the wider width"
  for (a, b) in [(0, 0), (0, 65535), (255, 255), (255, 0), (255, 256), (7, 6), (6, 7)] do
    unless sourceAccepts c a b == expected a b do throw s!"{c.name} source mismatch at {a}, {b}"
    let machine : Verification.ReuseEvaluator.Machine := {publicStream := [a, b]}
    unless (machine.run instructions).isOk == expected a b do
      throw s!"{c.name} row mismatch at {a}, {b}"

run_cmd do
  for (c, test) in [(strict, fun a b => decide (a < b)), (inclusive, fun a b => decide (a ≤ b)),
      (descending, fun a b => decide (a > b)), (lowerBound, fun a b => decide (a ≥ b))] do
    if let .error message := checkOrder c test then throwError message
    logInfo m!"passed source and ZKIR order cases for {c.name}"

#guard match strict.run ctx [("a", .uint 255 256), ("b", .uint 65535 257)] with
  | .error message => message == "noncanonical input 'a'"
  | .ok _ => _root_.Bool.false
#guard match strict.run ctx [("a", .uint 255 0), ("b", .uint 65535 65536)] with
  | .error message => message == "noncanonical input 'b'"
  | .ok _ => _root_.Bool.false
#guard sourceAccepts ordered 255 255
#guard sourceAccepts ordered 0 65535
#guard match ordered.run ctx [("a", .uint 255 255), ("b", .uint 65535 0)] with
  | .error message => message == "helper assertion failed"
  | .ok _ => _root_.Bool.false
#guard ordered.__observation.assertionDiagnostics.map (·.message) ==
  ["witness limit exceeded", "reversed witness limit missed"]

private def hostChecks : Except Diagnostic Lean.Json :=
  Control.compileTypedWithLimits {} ordered.__program
    "noctium.witness-circuit.UIntOrder.ordered.v1"

#guard match hostChecks with
  | .ok plan => plan.compress.contains "witness limit exceeded" &&
      plan.compress.contains "reversed witness limit missed" && plan.compress.contains "\"ult\""
  | .error _ => _root_.Bool.false

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (source, expected) in [
      ("noctium_circuit c where assert true end", "<input>:1:36: expected ','"),
      ("noctium_witness_circuit c where assert true end", "<input>:1:44: expected ','"),
      ("noctium_contract C where entry e uses c where assert true end end", "<input>:1:58: expected ','"),
      ("noctium_circuit c where assert true, secret end", "<input>:1:37: expected string literal"),
      ("noctium_circuit c where assert 1 < 2 < 3, \"chain\" end", "<input>:1:37: expected ','"),
      ("noctium_witness_circuit c where prove true end", "<input>:1:32: expected 'end'"),
      ("noctium_circuit c where output x : Bool := assertThen(true, true) end", "<input>:1:53: expected 'end'"),
      ("noctium_witness_circuit c where let x := assertUnit(true) end", "<input>:1:51: expected 'end'"),
      ("noctium_contract C where entry e uses c where absent m[k] end end", "<input>:1:58: expected 'as' or 'to'"),
      ("noctium_contract C where entry e uses c where require true end end", "<input>:1:54: expected '(', identifier or nlpath")] do
    match Parser.runParserCategory env `command source with
    | .error message => unless message == expected do throwError "unexpected parser error: {message}"
    | .ok _ => throwError "unexpected assertion syntax accepted: {source}"
  for (name, operation, message) in [(``strict, none, "expected a smaller left operand"),
      (``Limits, some "check", "ledger limit exceeded")] do
    let some (_, _, [row]) := (assertionRegistry.getState env).find? fun row =>
        row.1 == name && row.2.1 == operation | throwError "missing assertion for {name}"
    unless (row.getObjVal? "message").toOption == some (.str message) do
      throwError "wrong diagnostic for {name}"
  logInfo "passed fixed messages and rejected chained comparisons"

macro "twoChecks " name:ident : command =>
  `(noctium_witness_circuit $name where
      public first : Bool
      public second : Bool
      assert first, "first denied"
      assert second, "second denied"
      output accepted : Bool := disclose(second)
    end)

twoChecks macroChecks

run_cmd do
  let .ok plan := Control.compileTypedWithLimits {} macroChecks.__program
      "noctium.witness-circuit.UIntOrder.macroChecks.v1"
    | throwError "failed to lower macro assertions"
  let .ok functions := (plan.getObjVal? "functions").bind Json.getArr?
    | throwError "missing macro functions"
  let messages := functions.toList.flatMap fun function =>
    let body := ((function.getObjVal? "body").bind Json.getArr?).toOption.getD #[]
    body.toList.filterMap fun statement => (statement.getObjValAs? String "message").toOption
  unless messages == ["first denied", "second denied"] do
    throwError "wrong macro assertion messages {messages}"

end UIntOrder
