import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit batchInputs where
  private amounts : [Native, Native, Native]
end

noctium_contract LedgerLoops where
  cell total : Native
  constructor() where
  end
  entry applyBatch uses batchInputs arguments [amounts] where
    for index in 1 ..< 4 do
      read total as prior
      let updated := add(prior, index)
      write total := updated
    end
    for amount in amounts do
      read total as prior
      let updated := add(mul(prior, 10), disclose(amount))
      write total := updated
    end
    read total as result
    return sum : Native := result
  end
end

#guard (LedgerLoops.validate Capabilities.source).isOk

run_cmd do
  let [ep] := LedgerLoops.entrypoints | throwError "expected applyBatch"
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let inputs := (ep.circuit.inputs.map (·.name)).zip [Value.native 2, .native 4, .native 7]
  let .ok (_, state) := ep.run ctx inputs {cells := [("total", .native 0)]}
    | throwError "loop execution failed"
  unless state.cells.lookup "total" == some (.native 6247) do throwError "wrong loop order or bounds"

/-- finite range start exceeds its stop -/
#guard_msgs (substring := true) in
noctium_contract Backwards where
  entry bad uses batchInputs where
    for i in 3 ..< 2 do end
  end
end

/-- ledger iteration budget exceeded -/
#guard_msgs (substring := true) in
noctium_contract Unbounded where
  entry bad uses batchInputs where
    for i in 0 ..< 16385 do end
  end
end

/-- unknown Noctium value 'i' -/
#guard_msgs (substring := true) in
noctium_contract Leak where
  cell total : Native
  entry bad uses batchInputs where
    for i in 1 ..< 4 do end
    write total := i
  end
end

noctium_circuit loopControl where
  public enabled : Bool
end

noctium_contract RepeatedChecks where
  cell total : Native
  entry runBatch uses loopControl where
    for i in 0 ..< 0 do
      write total := 99
    end
    if enabled then {
      for i in 0 ..< 2 do
        read total as step
        assert boolNot(eq(step, 10)), "batch limit"
        write total := add(step, 1)
      end
    } else { }
  end
end

open Lean in
run_cmd do
  let some (_, _, rows) := (assertionRegistry.getState (← getEnv)).find? fun row =>
    row.1 == `RepeatedChecks && row.2.1 == some "runBatch" | throwError "missing loop diagnostics"
  unless rows.length == 2 do throwError "each iteration needs its own diagnostic"
  let [ep] := RepeatedChecks.entrypoints | throwError "expected runBatch"
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  for (enabled, start, expected) in [(Bool.true, 7, some 9), (Bool.false, 7, some 7),
      (Bool.true, 9, none)] do
    let result := ep.run ctx [("enabled", .bool enabled)] {cells := [("total", .native start)]}
    unless (result.toOption.bind fun (_, st) => st.cells.lookup "total") == expected.map Value.native do
      throwError "incorrect guarded iteration"
