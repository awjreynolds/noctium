import proofs.ConfidentialTokenMintSuccessor

/-! Shared-snapshot mint offers may have distinct fresh identifiers and still
compete for the same authenticated token read. The host supplies the current
snapshot and final decision. Revalidation models the supply conflict check
before atomic settlement. -/

namespace OpenZeppelinPort.ConfidentialTokenMintFreshSupply

open Noctium Noctium.Verification AtomicPair NativeRelation
open ConfidentialTokenMintPairRelease (Attempt result)
open ConfidentialTokenMintPair (applyReviewed)
open ConfidentialTokenMintNativeObservers (Trace frame)
open ConfidentialTokenMintSuccessor (binds committed_successor)
open ConfidentialTokenMintSupply (uint128Max)

abbrev State := Snapshot LedgerState LedgerState

def supplyMatches (s : State) (supply : Nat) : _root_.Bool :=
  decide (s.callee.cells.lookup "totalSupply" = some (.uint uint128Max supply))

/-- Revalidate the authenticated read on the supplied current state before
settling either source call. The host still supplies the final decision. -/
def revalidate (a : Attempt) (s : State) (supply : Nat) : Attempt :=
  {a with start := s, accepted := a.accepted && supplyMatches s supply}

theorem matching_read {a : Attempt} {supply : Nat}
    (old : a.start.callee.cells.lookup "totalSupply" = some (.uint uint128Max supply)) :
    result (revalidate a a.start supply) = result a := by
  simp [revalidate, result, supplyMatches, old]

theorem failed_read {a : Attempt} {s : State} {supply : Nat}
    (changed : s.callee.cells.lookup "totalSupply" ≠ some (.uint uint128Max supply)) :
    result (revalidate a s supply) = none ∧
    applyReviewed a.review a.id (revalidate a s supply).accepted a.ctx a.intent a.req a.inputs s = s ∧
    ConfidentialTokenMintChainObserver.observe (revalidate a s supply) = (Bool.false, none) := by
  have no : result (revalidate a s supply) = none := by
    simp [revalidate, result, supplyMatches, changed, commit, guard]
  have stopped := ConfidentialTokenMintChainObserver.refused no
  exact ⟨no, stopped.2, stopped.1⟩

/-- A positive committed mint invalidates a second linked proof's authenticated
supply read on the same token, even with a different, still-fresh intent ID.
The model rechecks the read before either successor is applied. -/
theorem distinct_fresh_offer_after_positive_mint {a b : Attempt} {next alternative : State}
    (winner : Trace a) (loser : Trace b)
    (winLinked : (frame winner).linked = Bool.true)
    (winInputs : binds a.inputs winner.callee.args winner.callee.streams = Bool.true)
    (winCommit : result a = some next)
    (loseLinked : (frame loser).linked = Bool.true)
    (loseCommit : result b = some alternative)
    (sameToken : a.review.token = b.review.token)
    (sameStart : a.start = b.start)
    (positive : 0 < a.req.value)
    (differentId : b.id ≠ a.id) :
    let old := (loser.callee.w.native "%input_oldSupply").val
    result (revalidate b b.start old) = some alternative ∧
    b.id ∉ next.spent ∧
    (frame loser).claim = some ⟨a.review.token.address,
      ConfidentialTokenMintCaller.mintSelector, loser.digest.val⟩ ∧
    result (revalidate b next old) = none ∧
    applyReviewed b.review b.id (revalidate b next old).accepted b.ctx b.intent b.req b.inputs next = next ∧
    ConfidentialTokenMintChainObserver.observe (revalidate b next old) = (Bool.false, none) := by
  intro old
  have nextFacts := committed_successor winner winLinked winInputs winCommit
  have initialWinner := winner.callee.matched.supplyCell
  have initialLoser := loser.callee.matched.supplyCell
  rw [winner.state, sameStart] at initialWinner
  rw [loser.state] at initialLoser
  let unsigned : Option Value → Nat := fun v => match v with
    | some (.uint _ n) => n
    | _ => 0
  have oldEqual : (winner.callee.w.native "%input_oldSupply").val = old :=
    congrArg unsigned (initialWinner.symm.trans initialLoser)
  have stale : next.callee.cells.lookup "totalSupply" ≠ some (.uint uint128Max old) := by
    rw [nextFacts.supply]
    intro same
    have totalEqual : (winner.callee.w.native "%v137").val = old :=
      congrArg unsigned same
    have amount := nextFacts.amount
    rw [totalEqual, oldEqual] at amount
    omega
  have spent := ((committed _).mp winCommit).2.2.1
  change next.spent = a.id :: a.start.spent at spent
  have fresh : b.id ∉ b.start.spent := ((committed _).mp loseCommit).2.1
  have notSpent : b.id ∉ next.spent := by simpa [spent, sameStart, differentId] using fresh
  obtain ⟨claim, preview, _⟩ := ConfidentialTokenMintNativeObservers.decoded_link_exact loser loseLinked
  exact ⟨(matching_read initialLoser).trans loseCommit, notSpent,
    by rw [claim, preview, sameToken], failed_read stale⟩

section Controls

open ConfidentialTokenMintPairExamples (after before ctx identifier inputs intent request reviewed)
open ConfidentialTokenMintRunExamples (expectedState expectedOutputs initial testContext)
open ConfidentialTokenMintImpactMachine (capReads uint128Cell runPlan)
open ConfidentialTokenMintCandidate (capArguments capStreams)
open ConfidentialTokenMintImpactPlan (Plan)

private def initial16 : State := {before with callee := initial 16}
private def copyId : IntentId := 42 :: List.replicate 31 0
private def winner16 : Attempt := ⟨reviewed, identifier, Bool.true, ctx, intent, request, inputs, initial16⟩
private def loser16 : Attempt :=
  {winner16 with id := copyId, review := {reviewed with identifier := copyId}}

private def tokenAfter (supply : Nat) : LedgerState :=
  {expectedState with cells := updateAssoc "totalSupply" (.uint uint128Max supply) expectedState.cells}

private def winner17 : State := {after with callee := tokenAfter 17}
private def loser17 : State := {winner17 with spent := copyId :: initial16.spent}

/-- Both fresh offers succeed separately at supply 16. After the first one
commits, the second ID is still fresh and the authenticated read rejects it. -/
theorem distinct_fresh_offers_control :
    result (revalidate winner16 initial16 16) = some winner17 ∧
    result (revalidate loser16 initial16 16) = some loser17 ∧
    copyId ∉ winner17.spent ∧
    result (revalidate loser16 winner17 16) = none ∧
    applyReviewed loser16.review copyId (revalidate loser16 winner17 16).accepted
      ctx intent request inputs winner17 = winner17 ∧
    ConfidentialTokenMintChainObserver.observe (revalidate loser16 winner17 16) = (Bool.false, none) := by
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by decide,
    failed_read (by decide)⟩

def planReplay (plan : Plan) (actual claimed : Nat) :=
  runPlan (initial actual) plan capArguments (capStreams.publicValues.set 18 (scalar claimed))
    expectedOutputs testContext

def supplyProjection (plan : Plan) (actual claimed : Nat) :=
  (planReplay plan actual claimed).map fun (count, outcome) =>
    (count, outcome.reads, outcome.ledger[6]?)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- Isolate the supply conflict in the checked plan. Key, pending, memo and
epoch state stay fixed. Updating the one old supply tape item repairs replay. -/
theorem checked_plan_supply_control {bytes : ArtifactBytes.Bytes} {plan : Plan}
    (checked : ConfidentialTokenMintImpactPlan.check bytes = Bool.true)
    (decoded : ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree bytes) = .ok plan) :
    supplyProjection plan 16 16 =
      some (55, capReads.set 14 (uint128Cell 16), some (.cell (uint128Cell 17))) ∧
    planReplay plan 17 16 = none ∧
    supplyProjection plan 17 17 =
      some (55, capReads.set 14 (uint128Cell 17), some (.cell (uint128Cell 18))) := by
  rw [(ConfidentialTokenMintImpactPlan.check_sound checked).2] at decoded
  cases decoded
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

end Controls

end OpenZeppelinPort.ConfidentialTokenMintFreshSupply
