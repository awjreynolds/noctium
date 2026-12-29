import tests.PairContracts
import Noctium.Testing.Pair

open Noctium.Testing

test_interface Vault
test_interface Token

private def key (n : Nat) := List.replicate 32 n

private def account (n : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((key n).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def deposit (n o : Nat) := Vault.deposit (key 1) o (account 1) n
private def withdraw (n o : Nat) := Vault.withdraw (key 1) o (account 1) n
private def move (s r n : Nat) := Token.transfer (key s) (account s) (account r) n
private def transfer := Noctium.EntryPointHash.hash "transfer"

private def books (p : PairState Vault Token) (credit user keeper : Nat) : Check Unit := do
  unless Vault.credits p.left (account 1) == some credit do throw "credit"
  unless Token.balances p.right (account 1) == some user do throw "user balance"
  unless Token.balances p.right (account 3) == some keeper do throw "custody balance"

private def initial : Check (PairState Vault Token) := do
  let t ← atAddress (key 4) (Token.deploy (account 1))
  let v ← atAddress (key 5) (Vault.deploy t.address (account 3))
  pair v t

private def trial (message : String) (first : Action Vault) (second : Option (Leg Token)) :
    Check Unit := do
  warp 100
  let a ← callPair (← initial) (deposit 20 11) (leg 11 (move 1 3 20))
  books a 20 80 20
  warp 110
  let b ← refusePair a message first second
  books b 20 80 20
  unless b.left.lastCall.isNone && b.right.lastCall.isNone do throw "stale outputs"
  let c ← callPair b (withdraw 5 319837251) (leg 319837251 (move 3 1 5))
  books c 15 85 15

private def cases : List (Check Unit) :=
  let child := leg 12 (move 1 3 5)
  let probe := fun address selector twice => Vault.probe address selector twice 110 (account 1) 5 12
  [trial "unmatched claim" (deposit 5 12) missing,
   trial "unmatched claim" (probe (key 6) transfer false) child,
   trial "unmatched claim" (probe (key 4) (key 7) false) child,
   trial "unmatched claim" (deposit 5 12) (leg 12 (move 1 3 6)),
   trial "unmatched claim" (deposit 5 12) (leg 12 (move 3 1 5)),
   trial "unmatched claim" (deposit 5 12) (leg 17 (move 1 3 5)),
   trial "duplicate claim" (probe (key 4) transfer true) child,
   trial "Token.transfer: balance" (deposit 81 12) (leg 12 (move 1 3 81)),
   trial "Vault.withdraw: excess" (withdraw 21 12) (leg 12 (move 3 1 21))]

private def reason (check : Check Unit) : String :=
  match (unit "pending" check).result with
  | .error message => message
  | .ok _ => "unexpected success"

#guard reason (trial "Token.transfer: balance" (withdraw 21 12) (leg 12 (move 3 1 21))) ==
  "unexpected refusal: Vault.withdraw: excess"
#guard reason (trial "Token.transfer: bal" (deposit 81 12) (leg 12 (move 1 3 81))) ==
  "unexpected refusal: Token.transfer: balance"
#guard reason (trial "unmatched claim" (deposit 5 12) missing) == "pair pending native replay and changed values"
#guard reason (trial "unmatched claim" (deposit 5 12) (leg 0 (move 1 3 5))) == "invalid child opening"

def main : IO Unit := do
  for check in cases do
    match check.run #[] with
    | .error message => throw (IO.userError message)
    | .ok (_, rows) => IO.println (Lean.Json.arr (rows.map fun r => if (r.json.getObjValAs? String "expected").toOption == some "accepted" then r.json.setObjVal! "changes" (.arr (r.changes ()).toArray) else r.json)).compress
