import Lean
import proofs.ConfidentialTokenMintFreshSupply
import proofs.ConfidentialTokenMintPairRollback

namespace OpenZeppelinPort.ConfidentialTokenMintFailureFrame

open Noctium Noctium.Verification AtomicPair
open ConfidentialTokenMintCaller (countCell successor)
open ConfidentialTokenMintPair (applyReviewed)
open ConfidentialTokenMintPairExamples (after before claim ctx fullSupply identifier inputs
  intent request reviewed)
open ConfidentialTokenMintRunExamples (expectedOutputs expectedState)
open ConfidentialTokenMintSupply
open ConfidentialTokenMintFreshSupply (State failed_read revalidate supplyMatches)
open ConfidentialTokenMintPairRelease (Attempt result)
open ConfidentialTokenMintPairRollback (reviewed_callee_failure_rolls_back
  reviewed_overflow_is_nonvacuous)

/-- The test fixture already contains one memo. The actual prefix prepends a
second memo, advances the epoch, and writes the new pending ciphertext. Its
cells still carry the original supply. -/
private def stagedAtCap : LedgerState :=
  {mintInitial fullSupply.callee with trees := expectedState.trees}

private theorem fixture_circuit : mintEntry.circuit.run ctx inputs.source = .ok expectedOutputs := by
  with_unfolding_all rfl

/-- The late supply failure discards the complete staged caller and callee
states. The exact pre-failure callee tree state is the successful fixture's
tree state, including both memos. The exact settled state is the entering
snapshot, including the previous pending ciphertext, the single memo,
epoch 5 and the unchanged caller and spent list. -/
theorem overflow_discards_staged_frame :
    mintEntry.circuit.run ctx inputs.source = .ok expectedOutputs ∧
    (runMintPrefix (mintEffectContext ctx) (expectedOutputs ++ inputs.source)
      (mintInitial fullSupply.callee)).map Prod.snd = .ok stagedAtCap ∧
    ConfidentialTokenMintCaller.run ctx (fun _ => .ok ()) request fullSupply.caller =
      .ok (claim, after.caller) ∧
    mintEntry.run ctx inputs.source fullSupply.callee =
      .error "scalar conversion exceeds unsigned bound" ∧
    applyReviewed reviewed identifier Bool.true ctx intent request inputs fullSupply =
      fullSupply := by
  obtain ⟨_, _, _, caller, _, error, _, settled, _⟩ := reviewed_overflow_is_nonvacuous
  exact ⟨fixture_circuit, by with_unfolding_all rfl, caller, error, settled⟩

private def shared : State :=
  {before with callee := ConfidentialTokenMintRunExamples.initial 16}

private def winner : Attempt := ⟨reviewed, identifier, Bool.true, ctx, intent, request, inputs, shared⟩

private def winnerState : State := {after with callee := supplyUpdatedState expectedState 17}

private def freshId : IntentId := 42 :: List.replicate 31 0

private def competing : Attempt :=
  {winner with id := freshId, review := {reviewed with identifier := freshId}}

private def settled (a : Attempt) : State :=
  applyReviewed a.review a.id a.accepted a.ctx a.intent a.req a.inputs a.start

private def effectsThrough (count : Nat) :=
  runEffectsWithGuardsAndEnv (mintEffectContext ctx) (mintEntry.effects.take count)
    (mintEntry.effectGuards.take count) (expectedOutputs ++ inputs.source)
    (mintInitial winnerState.callee)

set_option maxHeartbeats 600000 in
/-- The first mint writes supply 17 and extends existing history. The
competitor also succeeds on the original snapshot and its ID stays fresh.
Its old supply read refuses admission. Updating only that read reaches the
callee with a stale input ciphertext. The read at effect index 7 binds the
updated c1x. The comparison at index 8 then fails. Both refusals preserve the
winner's full snapshot. -/
theorem refreshed_supply_preserves_winner_frame :
    result (revalidate winner shared 16) = some winnerState ∧
    result (revalidate competing shared 16) = some {winnerState with spent := freshId :: shared.spent} ∧
    freshId ∉ winnerState.spent ∧
    result (revalidate competing winnerState 16) = none ∧
    settled (revalidate competing winnerState 16) = winnerState ∧
    supplyMatches winnerState 17 = Bool.true ∧
    ConfidentialTokenMintCaller.run ctx (fun _ => .ok ()) request winnerState.caller =
      .ok (claim, successor winnerState.caller 8) ∧
    mintEntry.circuit.run ctx inputs.source = .ok expectedOutputs ∧
    (effectsThrough 8).map (fun (env, state) =>
      (env.lookup "previousPending_c1x", env.lookup "previousC1X", state)) =
        .ok (some (.native 3), some (.native 1), winnerState.callee) ∧
    effectsThrough 9 = .error "state transition guard failed" ∧
    mintEntry.run ctx inputs.source winnerState.callee = .error "state transition guard failed" ∧
    settled (revalidate competing winnerState 17) = winnerState := by
  have stale := failed_read (a := competing) (s := winnerState) (supply := 16) (by decide)
  have caller : ConfidentialTokenMintCaller.run ctx (fun _ => .ok ()) request winnerState.caller =
      .ok (claim, successor winnerState.caller 8) := by with_unfolding_all rfl
  have mint : mintEntry.run ctx inputs.source winnerState.callee =
      .error "state transition guard failed" := by with_unfolding_all rfl
  have rollback := reviewed_callee_failure_rolls_back
    (r := competing.review) (id := freshId) (intent := intent) (req := request) (i := inputs)
    (s := winnerState) (by decide) (by decide) (by decide) caller (by decide) mint
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by decide, stale.1, stale.2.1,
    rfl, caller, fixture_circuit, by with_unfolding_all rfl, by with_unfolding_all rfl, mint,
    rollback.2.1⟩

open Lean in
run_cmd do
  let env ← getEnv
  for root in [``overflow_discards_staged_frame, ``refreshed_supply_preserves_winner_frame] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing mint failure frame theorem {root}"
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"{root}: {axioms}"

end OpenZeppelinPort.ConfidentialTokenMintFailureFrame
