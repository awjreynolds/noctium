import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Vault

private def put (account amount : Nat) := Vault.deposit (account := account) (amount := amount)
private def take (account amount : Nat) := Vault.withdraw (account := account) (amount := amount)

private def books (s : Snapshot Vault) (seven eight : Option Nat) (total : Nat) : Check Unit := do
  unless Vault.balances s 7 == seven do throw "wrong balance of account 7"
  unless Vault.balances s 8 == eight do throw "wrong balance of account 8"
  unless Vault.total s == some total do throw "wrong total"

def tests : List Test := [
  unit "a part and then the whole balance" do
    let a ← call (← Vault.deploy 20) (put 7 12)
    let b ← call a (put 8 20)
    let c ← call b (take 7 5)
    books c (some 7) (some 20) 27
    let d ← call c (take 7 7)
    books d (some 0) (some 20) 20,
  unit "one more than the balance changes nothing" do
    let a ← call (← Vault.deploy 20) (put 7 20)
    let b ← call a (put 8 20)
    let c ← refuse b "insufficient balance" (take 7 21)
    books c (some 20) (some 20) 40
    let d ← call c (take 7 20)
    books d (some 0) (some 20) 20
    let e ← refuse d "insufficient balance" (take 7 1)
    books e (some 0) (some 20) 20,
  unit "more than the total changes nothing" do
    let a ← call (← Vault.deploy 20) (put 7 20)
    let b ← refuse a "insufficient balance" (take 7 65535)
    books b (some 20) none 20,
  unit "limits of a deposit" do
    let a ← refuse (← Vault.deploy 20) "empty deposit" (put 7 0)
    let b ← refuse a "deposit exceeds the limit" (put 7 21)
    books b none none 0
    let c ← call b (put 7 20)
    books c (some 20) none 20,
  unit "an unknown account has nothing to take" do
    discard (refuse (← Vault.deploy 20) "missingKey" (take 7 0)),
  sequences "total is the sum" (Vault.deploy 20) {
    seed := 42
    runs := 8
    depth := 6
    calls := [
      fun g => put (randNat g 7 8).1 (randNat g 0 25).1,
      fun g => take (randNat g 7 8).1 (randNat g 0 25).1]
    invariants := [("total is the sum", fun s =>
      Vault.total s == some ((Vault.balances s 7).getD 0 + (Vault.balances s 8).getD 0))]
  }
]
