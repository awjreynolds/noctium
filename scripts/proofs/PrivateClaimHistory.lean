import proofs.PrivateClaimHistory

open Lean Noctium Noctium.PrivateClaimProofs Noctium.PrivateClaimVerification

run_cmd do
  let env ← getEnv
  for root in [``PrivateClaimHistory.result, ``PrivateClaimHistory.preserves,
      ``PrivateClaimHistory.replay, ``PrivateClaimHistory.nonempty_history] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing PrivateClaim history theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

-- Exercise the registered subject independently of the proof's result equation.
private def execute (ctx : EvalContext) (input : InputValues) (before : LedgerState) :=
  policy.subject.execute ⟨ctx, inputEnvironment input, before⟩

private def refusal (ctx : EvalContext) (input : InputValues) (before : LedgerState)
    (expected : String) : Except String Unit := do
  match execute ctx input before with
  | .error message => unless message == expected do throw s!"expected {expected}, got {message}"
  | .ok _ => throw s!"unexpected success in {expected} control"

private def check : Except String Unit := do
  -- This abstract oracle deliberately accepts two different private witnesses.
  let (outputs, after) ← execute fixtureContext fixtureValues (state 0 0 [(7, Bool.true)])
  unless outputs == [("nullifier", .native 0)] &&
      after.cells == (state 0 0 []).cells &&
      after.maps == (state 0 0 [(0, Bool.true), (7, Bool.true)]).maps do
    throw "wrong successful claim output or state"
  refusal fixtureContext secondFixtureValues after "state map key already present"
  for bit in [Bool.false, Bool.true] do
    -- A false map value lies outside the registered invariant. The source
    -- still checks key presence and rejects the attempted overwrite.
    let values := [(0, bit)]
    refusal fixtureContext fixtureValues (state 0 0 values) "state map key already present"
    for (root, campaign) in [(1, 0), (0, 1), (1, 1)] do
      let before := state root campaign values
      refusal fixtureContext fixtureValues before "state transition guard failed"
      refusal fixtureContext {fixtureValues with root := 2} before "circuit constraint failed"
      let failed := {fixtureContext with poseidon2 := fun _ _ _ => .error "fixture hash failure"}
      refusal failed fixtureValues before "fixture hash failure"

def main : IO Unit := do
  IO.ofExcept check
  IO.println "PrivateClaim history checked 4 theorems, source success and 21 ordered failure cases."
