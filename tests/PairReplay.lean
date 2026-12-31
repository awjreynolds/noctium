import tests.PairContracts
import tests.PairFaults
import tests.PairFeatures
import tests.PairStops
import Noctium.Testing.Pair

open Noctium.Testing

test_interface Vault
test_interface Token
test_interface Shares
test_interface Shop
test_interface Coins
test_interface Till
test_interface Lots
test_interface Office

private def key (n : Nat) := List.replicate 32 n

private def account (n : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((key n).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def deposit (n o : Nat) := Vault.deposit (key 1) o (account 1) n
private def silent (n o : Nat) := Vault.silent (key 1) o (account 1) n
private def generous (n o : Nat) := Vault.generous (key 1) o (account 1) n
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

private def buy (total amount nonce promised opening : Nat) :=
  Shop.buy (buyer := key 7) (amount := amount) (nonce := nonce) (promised := promised)
    (opening := opening) (newTotal := total)

private def mint (amount nonce : Nat) := Shares.mint (key 7) amount nonce

private def shopping : Check Unit := do
  let shares ← atAddress (key 4) (Shares.deploy (key 5))
  let shop ← atAddress (key 5) (Shop.deploy (key 4) (Desk_sold := 0))
  let a ← callPair (← pair shop shares) (buy 5 5 1 5 11) (leg 11 (mint 5 1))
  unless Shares.mint.minted a.right == some 5 do throw "result"
  let b ← refusePair a "unmatched claim: results" (buy 10 5 2 6 12) (leg 12 (mint 5 2))
  let c ← refusePair b "Shares.mint: nonce used" (buy 10 5 1 5 13) (leg 13 (mint 5 1))
  unless Shop.Desk_sold c.left == some 5 do throw "wallet rollback"
  let d ← callPair c (buy 12 7 2 7 14) (leg 14 (mint 7 2))
  unless Shop.Desk_sold d.left == some 12 do throw "wallet commit"
  unless Shares.shares d.right (key 7) == some 7 do throw "shares"
  let e ← callPair d (Shop.gift (key 7) 9 3 15) (leg 15 (mint 9 3))
  unless Shop.Desk_sold e.left == some 12 do throw "unused wallet"

private def twice : Check Unit := do
  warp 200
  discard (callPair (← initial) (deposit 20 11) (leg 11 (move 1 3 20)))
  modify fun state => { state with seconds := none }
  discard (callPair (← initial) (deposit 7 13) (leg 13 (move 1 3 7)))

private def till (coins : Nat := 4) : Check (PairState Till Coins) := do
  let child ← atAddress (key coins) Coins.deploy
  pair (← atAddress (key 5) (Till.deploy (key 4))) child

private def paid (amount : Nat) := leg 11 (Coins.pay (key 7) amount)

private def one (action : Action Till) (amount : Nat) : Check Unit := do
  discard (callPair (← till) action (paid amount))

private def refusedOne (message : String) (coins : Nat) (action : Action Till) (amount : Nat) : Check Unit := do
  discard (refusePair (← till coins) message action (paid amount))

private def office (action : Action Office) (child : Action Lots) : Check Unit := do
  let lots ← atAddress (key 4) Lots.deploy
  discard (callPair (← pair (← atAddress (key 5) (Office.deploy (key 4))) lots) action (leg 11 child))

private def wide := 4294967296

private def tills : List (String × Check Unit) :=
  [("exact amount", one (Till.exact (key 7) 20 11) 20),
   ("hashed amount", one (Till.hashed (key 7) 20 11) 20),
   ("no amount", one (Till.positive (key 4) (key 7) 20 false 11) 20),
   ("no clock", one (Till.timed (key 4) (key 7) 20 false 11) 20),
   ("clock", do warp 200; one (Till.timed (key 4) (key 7) 20 true 11) 20),
   ("late clock", do
     let p ← callPair (← till) (Till.exact (key 7) 20 11) (paid 20)
     warp 100
     discard (callPair p (Till.exact (key 7) 20 12) (leg 12 (Coins.pay (key 7) 20)))),
   ("other stop", office (Office.send 7 false 11) (Lots.sell 7)),
   ("other entry", office (Office.choose 7 false 11) (Lots.rent 7)),
   ("single call", do
     let p ← callRight (← till) (Coins.pay (key 8) 3)
     discard (callPair p (Till.exact (key 7) 20 11) (paid 20))),
   ("two claims", refusedOne "unmatched claim: no call" 4 (Till.double (key 4) (key 7) 20 true 11) 20),
   ("wide amount", one (Till.wide (key 7) 20 11) 20),
   ("chosen coins", one (Till.chosen (key 4) (key 7) 20 false 11) 20),
   ("wide amount refused", refusedOne "unmatched claim: arguments" 4 (Till.wide (key 7) wide 11) 1),
   ("chosen coins refused", refusedOne "unmatched claim: address" 9 (Till.chosen (key 9) (key 7) 20 false 11) 20)]

private def cases : List (String × Check Unit) :=
  let child := leg 12 (move 1 3 5)
  let probe := fun address selector twice => Vault.probe address selector twice 110 (account 1) 5 12
  [("missing", trial "unmatched claim: no call" (deposit 5 12) missing),
   ("address", trial "unmatched claim: address" (probe (key 6) transfer false) child),
   ("selector", trial "unmatched claim: selector" (probe (key 4) (key 7) false) child),
   ("amount", trial "unmatched claim: arguments" (deposit 5 12) (leg 12 (move 1 3 6))),
   ("direction", trial "unmatched claim: arguments" (deposit 5 12) (leg 12 (move 3 1 5))),
   ("opening", trial "unmatched claim: opening" (deposit 5 12) (leg 17 (move 1 3 5))),
   ("duplicate", trial "duplicate claim" (probe (key 4) transfer true) child),
   ("balance", trial "Token.transfer: balance" (deposit 81 12) (leg 12 (move 1 3 81))),
   ("parent", trial "Vault.withdraw: excess" (withdraw 21 12) (leg 12 (move 3 1 21))),
   ("shopping", shopping),
   ("two deployments", twice),
   ("credit without a claim", trial "Token.transfer: balance" (silent 81 12) (leg 12 (move 1 3 81))),
   ("credit alone", trial "unmatched claim: no call" (silent 81 12) missing),
   ("other child refused", trial "Token.transfer: balance" (deposit 5 12) (leg 99 (move 1 2 101))),
   ("wrong opening hides a gift",
     trial "unmatched claim: arguments" (generous 20 12) (leg 13 (move 1 3 20)))] ++ tills

private def reason (check : Check Unit) : String :=
  match (unit "pending" check).result with
  | .error message => message
  | .ok _ => "unexpected success"

#guard reason (trial "Token.transfer: balance" (withdraw 21 12) (leg 12 (move 3 1 21))) ==
  "expected refusal: Token.transfer: balance, actual: Vault.withdraw: excess"
#guard reason (trial "Token.transfer: bal" (deposit 81 12) (leg 12 (move 1 3 81))) ==
  "expected refusal: Token.transfer: bal, actual: Token.transfer: balance"
#guard reason (trial "unmatched claim: no call" (deposit 5 12) missing) ==
  "a pair waits for its native replay. Keep callPair and refusePair in the test itself"
#guard (reason (trial "unmatched claim" (deposit 5 12) missing)).startsWith
  "name the part of the claim that differs"
#guard reason (trial "unmatched claim: opening" (deposit 5 12) (leg 0 (move 1 3 5))) ==
  "invalid child opening"

private def detached : Check Unit := do
  discard (liftM ((trial "unmatched claim: no call" (deposit 5 12) missing).run' #[]))

#guard (reason detached).startsWith "a pair waits for its native replay"

private def openMint : Check Unit := do
  discard (refuseRight (← till) "Coins.pay: wrongCaller" (Coins.pay (key 7) 20))

#guard reason openMint == "expected refusal: Coins.pay: wrongCaller, actual: accepted"

private def ignoredResult : Check Unit := do
  let p ← callPair (← till) (Till.lax (key 4) (key 7) 101 false 11) (leg 11 (Coins.tryPay (key 7) 101))
  unless Till.credits p.left (key 7) == some 0 do throw "credit without coins"

#guard reason ignoredResult == "credit without coins"

#guard reason (do discard (callLeft (← till) (Till.wide (key 7) 20 11))) ==
  "Till.wide makes a contract call claim, use callPair or refusePair"

private def outputsAfterSingleCall : Check Unit := do
  let p ← callPair (← till) (Till.exact (key 7) 20 11) (paid 20)
  let p ← callRight p (Coins.pay (key 8) 3)
  if p.left.lastCall.isSome then throw "stale outputs"

#guard ((outputsAfterSingleCall.recorded { calls := #[] }).toOption.map (·.1.isOk)) == some true

private def mixed : Check Unit := do
  let p ← callPair (← initial) (deposit 20 11) (leg 11 (move 1 3 20))
  discard (call p.right (move 1 3 1))

#guard (Prod.fst <$> (mixed.recorded { calls := #[] }).toOption).any (·.isOk)

private def prepared : Check (Snapshot Token) := do
  return (← callPair (← initial) (deposit 20 11) (leg 11 (move 1 3 20))).right

private def continued := sequences "after a pair" prepared {
  seed := 1, runs := 1, depth := 1
  calls := [fun _ => move 1 3 1]
  invariants := [("any", fun _ => Bool.true)]
}

#guard (match continued.result with | .error message => message | .ok _ => "").startsWith
  "deploy a fresh contract for sequences"

private def lateFailure : Check Unit := do
  trial "unmatched claim: opening" (deposit 5 12) (leg 12 (move 1 3 5))
  throw "late"

#guard ((lateFailure.recorded { calls := #[] }).toOption.map (·.2.calls.size)) == some 5

def main (args : List String) : IO Unit := do
  let [runner] := args | throw (IO.userError "expected the replay runner")
  let session ← hashSession runner
  let thrown : Check Unit := do
    one (Till.hashed (key 7) 20 11) 20
    throw "late"
  let (outcome, state) ← Hash.resolve session fun hashes => thrown.recorded { calls := #[], hashes }
  let reason := match outcome with | .error message => message | .ok _ => "accepted"
  unless reason == "late" && state.calls.size == 3 do throw (IO.userError "a thrown test lost its steps")
  for (label, check) in cases do
    let (outcome, state) ← Hash.resolve session fun hashes => check.recorded { calls := #[], hashes }
    if let .error message := outcome then throw (IO.userError s!"{label}: {message}")
    IO.println (Lean.Json.mkObj [("label", .str label), ("trace", .arr (← pairSteps state.calls session))]).compress
