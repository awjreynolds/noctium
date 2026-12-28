import Noctium.Compiler
import Noctium.Testing

open Noctium
open scoped Noctium

noctium_circuit constructorStateView where
end

noctium_contract PushRead where
  cell saved : UInt 16
  list items : UInt 16
  constructor(amount : UInt 16) where
    initialize saved := amount
    read saved as seen
    pushFront items := seen
  end
  entry inspect uses constructorStateView where
    length items as count
    return sizeRead : UInt 64 := count
  end
end

noctium_contract NestedMember where
  set members : UInt 16
  counter total
  constructor(enabled : Bool, key : UInt 16) where
    if enabled then {
      member members[key] as found
      if found then { increment total by 1 } else { increment total by 2 }
    } else { }
  end
  entry inspect uses constructorStateView where
    read total as count
    return countRead : UInt 64 := count
  end
end

private def compareState (name : Lean.Name) (contract : Contract) (args : EvalEnv) :
    Except String Lean.Json := do
  let some ep := contract.entrypoints.head? | throw "missing entry"
  let plan ← (Backend.Impact.lower contract.state ep).mapError (·.message)
  let artifact ← Compiler.nativePlanJsonChecked TargetProfile.current name contract.state
    contract.constructor ep plan
  let (snapshot, _) ← (Testing.deployContract contract args []).run #[]
  let (_, rows) ← (Testing.call snapshot ⟨⟨ep, []⟩, [], [], [], []⟩).run #[]
  let some row := rows[0]? | throw "missing deployment"
  return Lean.Json.mkObj [("plan", artifact), ("call", row.json)]

def main : IO Unit := do
  for enabled in [Bool.false, Bool.true] do
    let amount := Value.uint 65535 (if enabled then 42 else 0)
    for result in [
        compareState `PushRead PushRead [("amount", amount)],
        compareState `NestedMember NestedMember [("enabled", .bool enabled), ("key", amount)]] do
      IO.println (← IO.ofExcept result).compress
