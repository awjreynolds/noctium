import Noctium.Testing
open Noctium.Testing
open scoped Noctium

noctium_circuit ownerInputs where
  private secret : Bytes32
end

noctium_contract OwnerCheck where
  sealed cell owner : Bytes32
  constructor(digest : Bytes32) where
    initialize owner := digest
  end
  entry authenticate uses ownerInputs where
    read owner as expected
    assert eq(persistentHash32(secret), expected), "not the owner"
  end
end

test_interface OwnerCheck

private def digest : List Nat :=
  [75, 176, 111, 142, 78, 58, 119, 21, 210, 1, 213, 115, 208, 170, 66, 55,
   98, 229, 93, 171, 214, 26, 44, 2, 39, 143, 165, 108, 198, 210, 148, 224]

private def authenticate (byte : Nat) :=
  OwnerCheck.authenticate (secret := List.replicate 32 byte)

def ownerTest := unit "owner hash" do
  let start ← OwnerCheck.deploy (digest := digest)
  let accepted ← call start (authenticate 7)
  discard (refuse accepted "not the owner" (authenticate 8))
  let changed ← OwnerCheck.deploy (digest := digest.set 0 74)
  discard (refuse changed "not the owner" (authenticate 7))

run_cmd do
  if let .error reason := ownerTest.result then throwError "{reason}"
