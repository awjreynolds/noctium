import tests.GroupedCallArguments
import tests.GroupedCallResults

open Noctium

private def emitted (contract : Contract) (name : Lean.Name) (called : String) :
    Except String (String × String) := do
  let some ep := contract.entrypoints.find? (·.name == called) | throw "missing entry"
  let ep := Passes.pruneEntrypoint ep
  let (plan, circuit) ← (Backend.Zkir.lowerPrunedEntrypoint contract.state ep
    Compile.shippedRewrites).mapError (·.message)
  let plan ← Compiler.nativePlanJsonChecked .current name contract.state contract.constructor ep plan
    Bool.false
  pure (plan.compress ++ "\n", circuit.pretty ++ "\n")

private def fixture (file : String) : IO String :=
  IO.FS.readFile s!"runtime/tests/fixtures/grouped-call/{file}"

#guard_msgs in
run_cmd do
  for (source, contract, name, called) in [
      ("GroupedCallArguments", OrderVault, `OrderVault, "forward"),
      ("GroupedCallArguments", OrderTarget, `OrderTarget, "pay"),
      ("GroupedCallResults", PaymentVault, `PaymentVault, "forward"),
      ("GroupedCallResults", PaymentTarget, `PaymentTarget, "pay")] do
    let (plan, circuit) ← Lean.ofExcept (emitted contract name called)
    unless (← fixture s!"{source}/{name}.{called}.impact.json") == plan &&
        (← fixture s!"{source}/{name}.{called}.zkir") == circuit do
      throwError "run scripts/replay-native-220.py committed --update to renew {name}.{called}"
