import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Vault

private def key (byte : Nat) := List.replicate 32 byte

private def account (byte : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((key byte).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def funded : Check (Snapshot Vault) := do
  call (← Vault.deploy (maxBalance := 100)) (Vault.deposit (account := account 1) (amount := 40))

def tests : List Test := [
  unit "owner withdraws" do
    let a ← call (← funded) (Vault.withdraw (secret := key 1) (amount := 15))
    unless Vault.balances a (account 1) == some 25 do throw "wrong balance"
    unless Vault.latest a == some 40 do throw "wrong latest deposit",
  unit "more than the balance" do
    let a ← refuse (← funded) "insufficient balance" (Vault.withdraw (secret := key 1) (amount := 41))
    unless Vault.balances a (account 1) == some 40 do throw "the refusal changed the balance",
  unit "up to the limit" do
    let a ← call (← funded) (Vault.deposit (account := account 1) (amount := 60))
    discard (refuse a "account limit exceeded" (Vault.deposit (account := account 1) (amount := 1))),
  unit "another secret" do
    discard (refuse (← funded) "missingKey" (Vault.withdraw (secret := key 2) (amount := 1)))
]
