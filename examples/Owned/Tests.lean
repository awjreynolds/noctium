import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Mine

private def key (byte : Nat) := List.replicate 32 byte

private def account (byte : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((key byte).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def start := Mine.deploy (ownerHash := account 1)

private def mint (signer recipient amount : Nat) :=
  Mine.mint (secret := key signer) (to := account recipient) (amount := amount)

private def send (signer sender receiver amount : Nat) :=
  Mine.transfer (secret := key signer) (sender := account sender)
    (receiver := account receiver) (amount := amount)

private def checkBooks (s : Snapshot Mine) (alice bob : Nat) : Check Unit := do
  unless Mine.balances s (account 2) == some alice do throw "wrong Alice balance"
  unless Mine.balances s (account 3) == some bob do throw "wrong Bob balance"
  unless Mine.supply s == some (alice + bob) do throw "wrong supply"

def tests : List Test := [
  unit "mint and transfer" do
    let a ← call (← start) (mint 1 2 40)
    let b ← call a (mint 1 2 5)
    let c ← call b (send 2 2 3 15)
    checkBooks c 30 15
    checkBooks (← call c (send 3 3 2 15)) 45 0,
  unit "wrong spender" do
    let a ← call (← start) (mint 1 2 40)
    discard (refuse a "wrong spender" (send 3 2 3 15)),
  unit "insufficient balance" do
    let a ← call (← start) (mint 1 2 40)
    discard (refuse a "insufficient balance" (send 2 2 3 41)),
  unit "self transfer" do
    let a ← call (← start) (mint 1 2 40)
    discard (refuse a "same account" (send 2 2 2 10)),
  unit "supply overflow" do
    let a ← call (← start) (mint 1 2 4294967295)
    let b ← refuse a "supply overflow" (mint 1 3 1)
    unless Mine.supply b == some 4294967295 && Mine.balances b (account 3) == none do
      throw "overflow changed the books",
  unit "stranger mint" do
    discard (refuse (← start) "not the owner" (mint 2 2 40)),
  unit "largest and zero transfer" do
    let a ← call (← start) (mint 1 2 4294967295)
    let b ← call a (send 2 2 3 4294967295)
    checkBooks b 0 4294967295
    checkBooks (← call b (send 2 2 3 0)) 0 4294967295,
  unit "third account" do
    let a ← call (← start) (mint 1 4 7)
    let b ← call a (mint 1 2 40)
    let c ← call b (send 2 2 3 15)
    unless Mine.balances b (account 4) == some 7 && Mine.balances b (account 3) == none do
      throw "the mint changed another account"
    unless Mine.balances c (account 4) == some 7 && Mine.balances c (account 2) == some 25 &&
        Mine.balances c (account 3) == some 15 && Mine.supply c == some 47 do
      throw "the transfer changed another account"
]
