import proofs.PrivateClaimConstructor
import Noctium.Testing

open Lean Noctium Noctium.PrivateClaimConstructor
open Noctium.PrivateClaimProofs (fixtureContext state)

run_cmd do
  let env ← getEnv
  for root in [``run_iff, ``constructed, ``establishes_invariant, ``claims_use_the_arguments,
      ``emitted_agrees] do
    unless (env.find? root).any (·.isTheorem) do throwError "missing constructor theorem {root}"
    for used in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

private def demand (condition : _root_.Bool) (message : String) : Except String Unit := do
  unless condition do throw message

private def refused (result : Except String α) (reason : String) : Except String Unit :=
  match result with
  | .ok _ => throw s!"accepted, expected: {reason}"
  | .error found => demand (found == reason) s!"expected {reason}, got {found}"

private def deployed (env : EvalEnv) : Except String LedgerState := do
  let (snapshot, _) ← (Testing.deployContract PrivateClaim env []).run #[]
  return snapshot.ledger

private def sameLedger (left right : LedgerState) : _root_.Bool :=
  ["acceptedRoot", "campaignId"].all (fun name =>
    left.cells.lookup name == right.cells.lookup name) &&
  left.maps.lookup "spent" == right.maps.lookup "spent" &&
  left.cells.length == right.cells.length && left.maps.length == right.maps.length &&
  {left with cells := [], maps := []} == {right with cells := [], maps := []}

private def machine (plan : Json) (env : EvalEnv) : Except String Verification.NativeState.Machine :=
  (decode plan).bind (·.execute env)

private def builds (plan : Json) (root campaign : Nat) : Except String Unit := do
  let env := arguments root campaign
  let built ← run fixtureContext env
  demand (built == state root campaign []) "the constructor built another state"
  demand (sameLedger built (← deployed env)) "the test deployment built another state"
  let native ← machine plan env
  let expected := if bounds : root < Field.modulus ∧ campaign < Field.modulus then
    some (Verification.NativeState.initial ⟨root, bounds.1⟩ ⟨campaign, bounds.2⟩ []) else none
  demand (decide (some native.stack = expected.map (·.stack)) && native.reads.isEmpty)
    "the emitted constructor built another state"

private def check (plan : Json) : Except String Unit := do
  let reading ← decode plan
  demand (decide (reading = expected)) "the emitted constructor reads other arguments"
  let last := Field.modulus - 1
  for (root, campaign) in [(0, 0), (1, 2), (0, last), (last, 0), (last, last)] do
    builds plan root campaign
  refused (run fixtureContext (arguments Field.modulus 0)) "noncanonical value 'root'"
  refused (run fixtureContext (arguments 0 Field.modulus)) "noncanonical value 'campaign'"
  refused (machine plan (arguments Field.modulus 0)) "noncanonical root"
  refused (machine plan (arguments 0 Field.modulus)) "noncanonical campaign"
  for env in [[], (arguments 1 2).take 1, (arguments 1 2).reverse,
      arguments 1 2 ++ [("extra", .native 3)]] do
    refused (run fixtureContext env) "wrong constructor arguments"
    refused (machine plan env) "wrong constructor arguments"

private def changes (plan : Json) : Except String Unit := do
  let raw ← plan.getObjVal? "constructor"
  let rows ← (← raw.getObjVal? "initializers").getArr?
  let parameters ← (← raw.getObjVal? "parameters").getArr?
  let source (row : Json) (name : String) : Except String Json := do
    let value ← row.getObjVal? "value"
    let expression ← value.getObjVal? "expression"
    return row.setObjVal! "value"
      (value.setObjVal! "expression" (expression.setObjVal! "name" (.str name)))
  let [first, second] := rows.toList | throw "expected two initializers"
  for changed in [
      raw.setObjVal! "initializers" (.arr #[← source first "campaign", ← source second "root"]),
      raw.setObjVal! "initializers" (.arr rows.reverse),
      raw.setObjVal! "initializers" (.arr #[first]),
      raw.setObjVal! "parameters" (.arr parameters.reverse),
      raw.setObjVal! "unknown" .null] do
    refused (decode (plan.setObjVal! "constructor" changed)) "unexpected claim constructor"

def main (args : List String) : IO Unit := do
  let [directory] := args | throw <| IO.userError "expected the claim directory"
  let bytes ← IO.FS.readFile (System.FilePath.mk directory / "PrivateClaim.claim.impact.json")
  let plan ← IO.ofExcept (Json.parse bytes)
  IO.ofExcept (check plan)
  IO.ofExcept (changes plan)
  IO.println "PrivateClaim: the constructor and the emitted plan built the same five states"
