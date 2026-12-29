import Contract
import Noctium.Testing.Pair

open Noctium.Testing
test_interface Token
test_interface Vault

private def secret (n : Nat) := List.replicate 32 n
private def account (n : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((secret n).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def user := account 1
private def keeper := account 3

private def deposit (amount opening : Nat) :=
  Vault.deposit (secret := secret 1) (opening := opening) (user := user) (amount := amount)
private def pay (amount : Nat) :=
  Token.transfer (secret := secret 1) (sender := user) (receiver := keeper) (amount := amount)

private def start : Check (PairState Vault Token) := do
  let token ← atAddress (List.replicate 32 4) (Token.deploy (founder := user) (supply := 100))
  let vault ← atAddress (List.replicate 32 5) (Vault.deploy (token := token.address) (keeper := keeper))
  pair vault token

private def books (p : PairState Vault Token) (credit held kept : Nat) : Check Unit := do
  unless Vault.credits p.left user == some credit do throw "wrong credit"
  unless Token.balances p.right user == some held do throw "wrong user balance"
  unless Token.balances p.right keeper == some kept do throw "wrong vault balance"

def tests : List Test := [
  unit "credit only with the transfer" do
    let a ← callPair (← start) (deposit 20 11) (leg 11 (pay 20))
    books a 20 80 20
    let b ← refusePair a "unmatched claim: no call" (deposit 5 12) missing
    let c ← refusePair b "unmatched claim: arguments" (deposit 5 12) (leg 12 (pay 4))
    let d ← refusePair c "Token.transfer: balance" (deposit 81 12) (leg 12 (pay 81))
    books d 20 80 20
    let e ← callPair d (deposit 5 12) (leg 12 (pay 5))
    books e 25 75 25,
  unit "token alone" do
    let token ← Token.deploy (founder := user) (supply := 100)
    let a ← call token (pay 20)
    discard (refuse a "balance" (pay 81))
]
