import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit taggedRecipientCollisionInputs where
  public domain : Bytes32
  public ownBytes : Bytes32
  public otherA : Bytes32
  public otherB : Bytes32
  public skipped : Bool
  public sameBytesIsContract : Bool
end

noctium_circuit taggedRecipientAcceptInputs where
  public color : Bytes32
  public amount : UInt 128
end

noctium_contract TaggedRecipientCollision where
  entry distribute uses taggedRecipientCollisionInputs where
    readSelf as own
    assert eq(own, ownBytes), "own does not match ownBytes"
    mintUnshieldedTo(domain, 10, true, own) as color
    incUnshieldedOutputs(color, 7, true)
    claimUnshieldedCoinSpend(color, 7, true, true, own)
    incUnshieldedInputs(color, 7, true)
    incUnshieldedOutputs(color, 5, true)
    claimUnshieldedCoinSpend(color, 5, true, true, otherA)
    incUnshieldedOutputs(color, 3, true)
    claimUnshieldedCoinSpend(color, 3, true, sameBytesIsContract, ownBytes)
    when sameBytesIsContract incUnshieldedInputs(color, 3, true)
    incUnshieldedOutputs(color, 2, true)
    claimUnshieldedCoinSpend(color, 2, true, true, otherB)
    when skipped incUnshieldedOutputs(color, 11, true)
    when skipped claimUnshieldedCoinSpend(color, 11, true, false, otherB)
  end
  entry accept uses taggedRecipientAcceptInputs where
    receiveUnshielded(color, amount)
  end
end

private def recipientCollisionColor : List Nat := List.replicate 32 42
private def recipientCollisionOwn : List Nat := List.replicate 32 9
private def recipientCollisionA : List Nat := List.replicate 32 23
private def recipientCollisionB : List Nat := List.replicate 32 41

private def runRecipientCollision (skipped : _root_.Bool)
    (ownBytes : List Nat := recipientCollisionOwn) : Except String (EvalEnv × LedgerState) := do
  let some operation := TaggedRecipientCollision.entrypoints.find?
      (fun (candidate : Entrypoint) => candidate.name == "distribute")
    | throw "missing distribute entrypoint"
  let context : EvalContext := {
    modulus := Field.modulus,
    poseidon2 := fun _ _ _ => .error "unused",
    persistentHash32 := fun _ => .ok recipientCollisionColor,
    ownContractAddress := some recipientCollisionOwn
  }
  operation.run context [
    ("domain", .bytes 32 (List.range 32)),
    ("ownBytes", .bytes 32 ownBytes),
    ("otherA", .bytes 32 recipientCollisionA),
    ("otherB", .bytes 32 recipientCollisionB),
    ("skipped", .bool skipped),
    ("sameBytesIsContract", .bool Bool.false)
  ] {}

private def recipientCollisionSpend (isContract : _root_.Bool) (recipient : List Nat) : SpendClaimKey := {
  color := recipientCollisionColor,
  isUnshielded := Bool.true,
  isContract := isContract,
  recipient := recipient
}

#guard match runRecipientCollision Bool.false with
  | .ok (_, state) =>
    state.unshieldedMints == [(List.range 32, 10)] &&
    state.unshieldedInputs.lookup {color := recipientCollisionColor, isUnshielded := Bool.true} == some 17 &&
    state.unshieldedOutputs.lookup {color := recipientCollisionColor, isUnshielded := Bool.true} == some 17 &&
    state.unshieldedSpendClaims.length == 4 &&
    state.unshieldedSpendClaims.lookup (recipientCollisionSpend Bool.true recipientCollisionOwn) == some 17 &&
    state.unshieldedSpendClaims.lookup (recipientCollisionSpend Bool.false recipientCollisionOwn) == some 3 &&
    state.unshieldedSpendClaims.lookup (recipientCollisionSpend Bool.true recipientCollisionA) == some 5 &&
    state.unshieldedSpendClaims.lookup (recipientCollisionSpend Bool.true recipientCollisionB) == some 2
  | .error _ => Bool.false

#guard match runRecipientCollision Bool.true with
  | .ok (_, state) =>
    state.unshieldedOutputs.lookup {color := recipientCollisionColor, isUnshielded := Bool.true} == some 28 &&
    state.unshieldedSpendClaims.lookup (recipientCollisionSpend Bool.false recipientCollisionB) == some 11
  | .error _ => Bool.false

#guard match runRecipientCollision Bool.false recipientCollisionA with
  | .error _ => Bool.true
  | .ok _ => Bool.false
