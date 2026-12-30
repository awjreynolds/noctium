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

noctium_contract GuardedReads where
  cell saved : UInt 16
  map slots : UInt 16 => UInt 16
  set members : UInt 16
  counter total
  list items : UInt 16
  constructor(enabled : Bool, amount : UInt 16) where
    initialize saved := amount
    read saved as initial
    pushFront items := initial
    when enabled pushFront items := initial
    if enabled then {
      increment total by 1
      reset total
      read saved as seen
      if eq(seen, amount) then { increment total by seen } else { increment total by 1 }
      read total as current
      if eq(current, 42) then { decrement total by 1 } else { reset total }
      insert slots[seen] := seen
      read slots[seen] as stored
      if eq(stored, amount) then { insert members[stored] } else { reset members }
      member slots[stored] as existsInMap
      if existsInMap then { pushFront items := 7 } else { reset slots }
      member members[stored] as existsInSet
      assert existsInSet, "missing member"
      remove members[stored]
      remove slots[stored]
      insert members[stored]
      reset members
      insert slots[seen] := stored
      reset slots
      pushFront items := stored
    } else { }
  end
  entry inspect uses constructorStateView where
    read total as count
    return countRead : UInt 64 := count
  end
end

noctium_contract ReadIntoRecords where
  cell saved : Native
  cell position : struct Position { amount : Native active : Bool }
  tree positions : Bytes32 => struct Position { amount : Native active : Bool }
  tree values : Bytes32 => Native => Native
  constructor(enabled : Bool, owner : Bytes32, amount : Native) where
    initialize saved := amount
    read saved as seen
    initialize position := fields(seen, enabled)
    when enabled insert positions[owner] := fields(seen, enabled)
    insert values[owner] := emptyMap
    insert values[owner][seen] := seen
  end
  entry inspect uses constructorStateView where
    read saved as current
    return amountRead : Native := current
  end
end

private def compareState (name : Lean.Name) (contract : Contract) (args : EvalEnv) :
    Except String Lean.Json := do
  let some ep := contract.entrypoints.head? | throw "missing entry"
  let plan ← (Backend.Impact.lower contract.state ep).mapError (·.message)
  let artifact ← Compiler.nativePlanJsonChecked TargetProfile.current name contract.state
    contract.constructor ep plan
  let (snapshot, _) ← (Testing.deployContract contract args []).run #[]
  let action : Testing.Action contract :=
    {request := ⟨ep, []⟩, guards := [], constraints := [], reads := [], stages := []}
  let (_, rows) ← (Testing.call snapshot action).run #[]
  let some row := rows[0]? | throw "missing deployment"
  return Lean.Json.mkObj [("plan", artifact), ("call", row.json)]

def main : IO Unit := do
  for enabled in [Bool.false, Bool.true] do
    let amount := Value.uint 65535 (if enabled then 42 else 0)
    for result in [
        compareState `PushRead PushRead [("amount", amount)],
        compareState `NestedMember NestedMember [("enabled", .bool enabled), ("key", amount)],
        compareState `GuardedReads GuardedReads [("enabled", .bool enabled), ("amount", .uint 65535 42)],
        compareState `ReadIntoRecords ReadIntoRecords
          [("enabled", .bool enabled), ("owner", .bytes 32 (List.range 32)), ("amount", .native 42)]] do
      IO.println (← IO.ofExcept result).compress
