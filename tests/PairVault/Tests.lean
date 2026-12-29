import Contract
import Noctium.Testing.Pair

open Noctium.Testing
test_interface Token
test_interface Vault

private def secret (n : Nat) := List.replicate 32 n
private def account (n : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((secret n).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def user := account 1
private def vault := List.replicate 32 5

private def approve (amount : Nat) :=
  Token.approve (secret := secret 1) (owner := user) (spender := vault) (amount := amount)
private def pull (amount : Nat) :=
  Token.transferFrom (holder := user) (receiver := vault) (amount := amount)
private def pay (amount : Nat) :=
  Token.transfer (holder := vault) (receiver := user) (amount := amount)
private def deposit (amount opening : Nat) :=
  Vault.deposit (secret := secret 1) (opening := opening) (user := user) (amount := amount)
private def withdraw (who amount opening : Nat) :=
  Vault.withdraw (secret := secret who) (opening := opening) (user := user) (amount := amount)

private def start : Check (PairState Vault Token) := do
  let token ← atAddress (List.replicate 32 4) (Token.deploy (founder := user) (supply := 100))
  let first ← atAddress vault (Vault.deploy (token := token.address))
  pair first token

private def books (p : PairState Vault Token) (credit held kept : Nat) : Check Unit := do
  unless Vault.credits p.left user == some credit do throw "wrong credit"
  unless Token.balances p.right user == some held do throw "wrong user balance"
  unless Token.balances p.right vault == some kept do throw "wrong vault balance"

def tests : List Test := [
  unit "deposit and withdraw" do
    let p ← callRight (← start) (approve 30)
    let p ← callPair p (deposit 20 11) (leg 11 (pull 20))
    books p 20 80 20
    let p ← refusePair p "unmatched claim: no call" (deposit 5 12) missing
    let p ← refusePair p "unmatched claim: arguments" (deposit 5 12) (leg 12 (pull 4))
    let p ← refusePair p "Token.transferFrom: allowance" (deposit 11 12) (leg 12 (pull 11))
    let p ← refuseRight p "Token.transfer: wrongCaller" (pay 20)
    let p ← refusePair p "Vault.withdraw: wrong user" (withdraw 2 15 13) (leg 13 (pay 15))
    let p ← refusePair p "Vault.withdraw: credit" (withdraw 1 21 13) (leg 13 (pay 21))
    books p 20 80 20
    let p ← callPair p (withdraw 1 15 13) (leg 13 (pay 15))
    books p 5 95 5,
  unit "token alone" do
    let token ← Token.deploy (founder := user) (supply := 100)
    let token ← call token (approve 20)
    discard (refuse token "wrong owner"
      (Token.approve (secret := secret 2) (owner := user) (spender := vault) (amount := 20)))
]
