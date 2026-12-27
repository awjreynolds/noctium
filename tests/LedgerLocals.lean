import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit localInputs where
  private delta : Native
end

noctium_contract LedgerLocals where
  cell total : Native
  cell previous : Native
  constructor() where
    initialize total := 10
  end
  entry applyDelta uses localInputs arguments [delta] where
    read total as before
    let updated := add(before, disclose(delta))
    write total := updated
    let saved := before
    write previous := saved
    read total as after
    return original : Native := saved
    return current : Native := after
    return expected : Native := updated
  end
end

private def ctx : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

run_cmd do
  let [ep] := LedgerLocals.entrypoints | throwError "expected applyDelta"
  let .ok (_, state) := ep.run ctx [("delta", .native 7)]
    {cells := [("total", .native 10), ("previous", .native 0)]} | throwError "local execution failed"
  unless state.cells.lookup "total" == some (.native 17) &&
      state.cells.lookup "previous" == some (.native 10) do throwError "lost the original read"

/-- duplicate Noctium value 'delta' -/
#guard_msgs (substring := true) in
noctium_contract DuplicateLocal where
  entry bad uses localInputs where
    let delta := 1
  end
end

/-- unknown Noctium value 'inner' -/
#guard_msgs (substring := true) in
noctium_contract EscapingLocal where
  cell total : Native
  entry bad uses localInputs where
    if true then { let inner := 1 } else { }
    write total := inner
  end
end

/-- undisclosed private parameter 'delta' -/
#guard_msgs (substring := true) in
noctium_contract PrivateLocal where
  cell total : Native
  entry bad uses localInputs where
    let hidden := delta
    write total := hidden
  end
end

noctium_circuit checkedInput where
  public enabled : Bool
  public amount : UInt 8
end

noctium_contract StrictLocal where
  cell marker : Native
  entry check uses checkedInput where
    if enabled then {
      let validated := sub(amount, 1)
      write marker := 1
    } else { }
  end
end

private def checkedLocal (enabled : _root_.Bool) (amount : Nat) : Except String Unit := do
  let [ep] := StrictLocal.entrypoints | throw "expected check"
  discard (ep.run ctx [("enabled", .bool enabled), ("amount", .uint 255 amount)]
    {cells := [("marker", .native 0)]})

#guard (checkedLocal Bool.true 1).isOk
#guard (checkedLocal Bool.false 0).isOk
#guard match checkedLocal Bool.true 0 with
  | .error message => message == "unsigned subtraction underflow"
  | .ok _ => Bool.false
