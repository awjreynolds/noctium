import Noctium.Frontend
import Noctium.Backend.Impact
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium

noctium_circuit selectedListInputs where
  private owner : Bytes32
  private sibling : Bytes32
  private value : Bytes 128
end

noctium_contract SelectedListRecovery where
  tree lists : Bytes32 => List Bytes 128

  entry seed uses selectedListInputs where
    reset lists[disclose(owner)]
    reset lists[disclose(sibling)]
    pushFront lists[disclose(sibling)] := disclose(value)
  end

  entry recover uses selectedListInputs where
    popFront lists[disclose(owner)]
    reset lists[disclose(owner)]
    length lists[disclose(owner)] as selectedCount
    headOrDefault lists[disclose(owner)] as (selectedPresent, selectedValue)
    length lists[disclose(sibling)] as siblingCount
    headOrDefault lists[disclose(sibling)] as (siblingPresent, siblingValue)
    return selectedLength : UInt 64 := selectedCount
    return selectedHasHead : Bool := selectedPresent
    return selectedHead : Bytes 128 := selectedValue
    return siblingLength : UInt 64 := siblingCount
    return siblingHasHead : Bool := siblingPresent
    return siblingHead : Bytes 128 := siblingValue
  end

  entry popOnly uses selectedListInputs where
    popFront lists[disclose(owner)]
  end

  entry inspect uses selectedListInputs where
    length lists[disclose(owner)] as count
    headOrDefault lists[disclose(owner)] as (present, headValue)
    return listLength : UInt 64 := count
    return hasHead : Bool := present
    return listHead : Bytes 128 := headValue
  end

  entry push uses selectedListInputs where
    pushFront lists[disclose(owner)] := disclose(value)
  end

  entry resetAndPush uses selectedListInputs where
    reset lists[disclose(owner)]
    pushFront lists[disclose(owner)] := disclose(value)
    length lists[disclose(owner)] as selectedCount
    headOrDefault lists[disclose(owner)] as (selectedPresent, selectedValue)
    length lists[disclose(sibling)] as siblingCount
    headOrDefault lists[disclose(sibling)] as (siblingPresent, siblingValue)
    return selectedLength : UInt 64 := selectedCount
    return selectedHasHead : Bool := selectedPresent
    return selectedHead : Bytes 128 := selectedValue
    return siblingLength : UInt 64 := siblingCount
    return siblingHasHead : Bool := siblingPresent
    return siblingHead : Bytes 128 := siblingValue
  end
end

private def selectedEntry (name : String) : Entrypoint :=
  match SelectedListRecovery.entrypoints.find? (·.name == name) with
  | some found => found
  | none => {name := "missing", circuit := {name := "missing"}}

private def owner (byte : Nat) : Value := .bytes 32 (List.replicate 32 byte)
private def payload (byte : Nat) : Value := .bytes 128 (List.replicate 128 byte)
private def selectedInputs (selected : Nat := 1) (value : Nat := 37) : List (String × Value) :=
  [("owner", owner selected), ("sibling", owner 2), ("value", payload value)]
private def selectedContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by selected List recovery"
}
private def initialState : LedgerState := {trees := [("lists", .map [])]}
private def seededState : LedgerState := {
  trees := [("lists", .map [(owner 2, .list [[payload 37]]), (owner 1, .list [])])]
}

#guard (selectedEntry "recover" |>.validate Capabilities.source SelectedListRecovery.state).isOk
#guard (Backend.Impact.lower SelectedListRecovery.state (selectedEntry "recover")).isOk
#guard (Backend.Zkir.lowerEntrypoint SelectedListRecovery.state (selectedEntry "recover")).isOk
#guard (selectedEntry "resetAndPush" |>.validate Capabilities.source SelectedListRecovery.state).isOk
#guard (Backend.Impact.lower SelectedListRecovery.state (selectedEntry "resetAndPush")).isOk
#guard (Backend.Zkir.lowerEntrypoint SelectedListRecovery.state (selectedEntry "resetAndPush")).isOk
#guard match (selectedEntry "seed").run selectedContext (selectedInputs) initialState with
  | .ok (_, state) => state == seededState
  | .error _ => Bool.false
#guard match (selectedEntry "recover").run selectedContext (selectedInputs) seededState with
  | .ok (outputs, state) =>
      state.trees.lookup "lists" == some (.map [(owner 1, .list []), (owner 2, .list [[payload 37]])]) &&
      outputs.lookup "selectedLength" == some (.uint (2 ^ 64 - 1) 0) &&
      outputs.lookup "selectedHasHead" == some (.bool Bool.false) &&
      outputs.lookup "selectedHead" == some (payload 0) &&
      outputs.lookup "siblingLength" == some (.uint (2 ^ 64 - 1) 1) &&
      outputs.lookup "siblingHasHead" == some (.bool Bool.true) &&
      outputs.lookup "siblingHead" == some (payload 37)
  | .error _ => Bool.false
#guard match (selectedEntry "popOnly").run selectedContext (selectedInputs) seededState with
  | .ok (_, state) =>
      state.trees.lookup "lists" == some (.map [
        (owner 1, .list []), (owner 2, .list [[payload 37]])
      ]) &&
      (match (selectedEntry "inspect").run selectedContext (selectedInputs) state with
       | .ok (outputs, _) => outputs.lookup "listLength" == some (.uint (2 ^ 64 - 1) 0) &&
           outputs.lookup "hasHead" == some (.bool Bool.false)
       | .error _ => Bool.false)
  | .error _ => Bool.false
#guard match (selectedEntry "recover").run selectedContext (selectedInputs 3) seededState with
  | .error message => message == "missing or non-list state value"
  | .ok _ => Bool.false
#guard match (selectedEntry "push").run selectedContext (selectedInputs) seededState with
  | .ok (_, state) =>
      match (selectedEntry "inspect").run selectedContext (selectedInputs) state with
      | .ok (outputs, _) =>
          outputs.lookup "listLength" == some (.uint (2 ^ 64 - 1) 1) &&
          outputs.lookup "hasHead" == some (.bool Bool.true) &&
          outputs.lookup "listHead" == some (payload 37)
      | .error _ => Bool.false
  | .error _ => Bool.false

#guard match (selectedEntry "seed").run selectedContext (selectedInputs 1 25) initialState with
  | .ok (_, seeded) =>
      match (selectedEntry "popOnly").run selectedContext (selectedInputs 1 25) seeded with
      | .ok (_, predecessor) =>
          predecessor.trees.lookup "lists" == some (.map [
            (owner 1, .list []), (owner 2, .list [[payload 25]])
          ]) &&
          (match (selectedEntry "push").run selectedContext
              (selectedInputs 1 53) predecessor with
           | .ok (_, after) => after.trees.lookup "lists" == some (.map [
               (owner 1, .list [[payload 53]]), (owner 2, .list [[payload 25]])
             ])
           | .error _ => Bool.false) &&
          (match (selectedEntry "resetAndPush").run selectedContext
              (selectedInputs 1 53) predecessor with
           | .ok (outputs, after) =>
               predecessor.trees.lookup "lists" == some (.map [
                 (owner 1, .list []), (owner 2, .list [[payload 25]])
               ]) &&
               after.trees.lookup "lists" == some (.map [
                 (owner 1, .list [[payload 53]]),
                 (owner 2, .list [[payload 25]])
               ]) &&
               outputs.lookup "selectedLength" == some (.uint (2 ^ 64 - 1) 1) &&
               outputs.lookup "selectedHasHead" == some (.bool Bool.true) &&
               outputs.lookup "selectedHead" == some (payload 53) &&
               outputs.lookup "siblingLength" == some (.uint (2 ^ 64 - 1) 1) &&
               outputs.lookup "siblingHasHead" == some (.bool Bool.true) &&
               outputs.lookup "siblingHead" == some (payload 25)
           | .error _ => Bool.false)
      | .error _ => Bool.false
  | .error _ => Bool.false
