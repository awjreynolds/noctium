import Noctium.Frontend

open scoped Noctium

noctium_circuit guardedNestedRecordSetInputs where
  public owner : Bytes32
  public active : Bool
  public amount : UInt 16
  public enabled : Bool
end

noctium_circuit nestedRecordSetSeedInputs where
  public owner : Bytes32
  public active : Bool
  public amount : UInt 16
end

noctium_contract GuardedNestedRecordSetMember where
  tree buckets : Bytes32 => Set struct Memo {
    active : Bool
    amount : UInt 16
  }

  entry seed uses nestedRecordSetSeedInputs where
    member buckets[owner] as initialized
    when eq(initialized, false) reset buckets[owner]
    insert buckets[owner][fields(active, amount)]
  end

  entry inspect uses guardedNestedRecordSetInputs where
    when enabled member buckets[owner][fields(active, amount)] as present
    return isPresent : Bool := present
  end
end

open Noctium

private def guardedRecordSetContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
}

private def guardedRecordSetEntry (name : String) : Entrypoint :=
  (GuardedNestedRecordSetMember.entrypoints.find? (·.name == name)).getD
    {name := "missing", circuit := {name := "missing"}}

private def guardedRecordSetArgs (owner : List Nat) (active : _root_.Bool)
    (amount : Nat) : EvalEnv := [
  ("owner", .bytes 32 owner),
  ("active", .bool active),
  ("amount", .uint 65535 amount)
]

private def guardedRecordSetSeed (owner : List Nat) (active : _root_.Bool)
    (amount : Nat) (state : LedgerState) : Except String LedgerState := do
  let (_, after) ← (guardedRecordSetEntry "seed").run guardedRecordSetContext
    (guardedRecordSetArgs owner active amount) state
  return after

private def guardedRecordSetInspect (owner : List Nat) (active : _root_.Bool)
    (amount : Nat) (enabled : _root_.Bool) (state : LedgerState) : Except String _root_.Bool := do
  let (outputs, after) ← (guardedRecordSetEntry "inspect").run guardedRecordSetContext
    (guardedRecordSetArgs owner active amount ++ [("enabled", .bool enabled)]) state
  if after != state then throw "membership query changed the Set"
  let some (.bool present) := outputs.lookup "isPresent"
    | throw "membership query omitted its Bool result"
  return present

private def guardedOwnerA : List Nat := List.replicate 32 17
private def guardedOwnerB : List Nat := List.replicate 32 34
private def guardedMissingOwner : List Nat := List.replicate 32 51

private def guardedRecordSetState : Except String LedgerState := do
  let initial : LedgerState := {trees := [("buckets", .map [])]}
  let first ← guardedRecordSetSeed guardedOwnerA _root_.Bool.true 513 initial
  let second ← guardedRecordSetSeed guardedOwnerB _root_.Bool.true 513 first
  guardedRecordSetSeed guardedOwnerB _root_.Bool.false 514 second

#guard match guardedRecordSetState with
  | .ok state =>
    (guardedRecordSetInspect guardedOwnerA _root_.Bool.true 513 _root_.Bool.true state).toOption == some _root_.Bool.true &&
    (guardedRecordSetInspect guardedOwnerA _root_.Bool.false 514 _root_.Bool.true state).toOption == some _root_.Bool.false &&
    (guardedRecordSetInspect guardedOwnerB _root_.Bool.true 513 _root_.Bool.true state).toOption == some _root_.Bool.true &&
    (guardedRecordSetInspect guardedOwnerB _root_.Bool.false 514 _root_.Bool.true state).toOption == some _root_.Bool.true &&
    (guardedRecordSetInspect guardedMissingOwner _root_.Bool.true 513 _root_.Bool.false state).toOption == some _root_.Bool.false &&
    match guardedRecordSetInspect guardedMissingOwner _root_.Bool.true 513 _root_.Bool.true state with
    | .error message => message == "missing record Set parent 'buckets'"
    | .ok _ => _root_.Bool.false
  | .error _ => _root_.Bool.false
