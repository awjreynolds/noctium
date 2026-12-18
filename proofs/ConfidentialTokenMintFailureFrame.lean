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
open ConfidentialTokenMintInputCompleteness (Inputs)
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

private def refreshedInputs : Inputs :=
  {inputs with previous1 := (3, 9), previous2 := (14, 20), epoch := 7}

private def refreshed : Attempt := {competing with inputs := refreshedInputs}

private def refreshedOutputs : EvalEnv := mintCircuitOutputs (5, 13) (25, 36) (3, 6) 8

private def refreshedState : State :=
  let account := Value.bytes 32 request.recipient
  let creditedMemo := [Value.native 3, .native 6, .native 8]
  let earlierMemo := [Value.native 11, .native 12, .native 13]
  let epochs := updateAssoc "creditEpochs" (.map [(account, .scalar (.uint (2 ^ 64 - 1) 7))])
    winnerState.callee.trees
  let memos := updateAssoc "memos" (.map [(account, .list [creditedMemo, creditedMemo, earlierMemo])])
    epochs
  let trees := updateAssoc "pending" (.map [(account, mintPendingCiphertext 5 13 25 36)]) memos
  ⟨successor winnerState.caller 8, {supplyUpdatedState winnerState.callee 18 with trees},
    freshId :: winnerState.spent⟩

private def staleEpoch : Attempt := {refreshed with inputs := {refreshedInputs with epoch := 6}}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 700000 in
/-- From the real winning snapshot, a fresh competitor whose pending inputs
match the new ciphertext and whose requested epoch is 7 commits at supply
18. Its complete successor has three memos, count 9 and both spent IDs.
Keeping epoch 6 with the same refreshed ciphertext rejects and preserves
the winning snapshot. -/
theorem fully_refreshed_offer_commits :
    result (revalidate winner shared 16) = some winnerState ∧
    mintEntry.run ctx refreshedInputs.source winnerState.callee =
      .ok (refreshedOutputs, refreshedState.callee) ∧
    result (revalidate refreshed winnerState 17) = some refreshedState ∧
    mintEntry.run ctx staleEpoch.inputs.source winnerState.callee =
      .error "state transition guard failed" ∧
    result (revalidate staleEpoch winnerState 17) = none ∧
    settled (revalidate staleEpoch winnerState 17) = winnerState := by
  refine ⟨refreshed_supply_preserves_winner_frame.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
    with_unfolding_all rfl

open NativeRelation
open ConfidentialTokenMintImpactMachine (encode fieldCell bitCell runPlan)

private def refreshedTape : List Scalar :=
  [5, 7, 3, 9, 14, 20, 7, 1, 1, 5, 7, 3, 9, 14, 20, 1, 1, 7, 17].map scalar

private def refreshedReads : List ConfidentialTokenMintImpactMachine.Cell :=
  [5, 7, 3, 9, 14, 20, 7, 1].map fieldCell ++
    [bitCell Bool.true, .record .jubjubKey ([5, 7].map scalar),
     .record .pending ([3, 9, 14, 20].map scalar), bitCell Bool.true, bitCell Bool.true,
     .u64 7, fieldCell 17]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- The checked mint plan runs on the complete winning ledger and matches
all twelve encoded successor slots and fifteen reads. Keeping the old epoch
input rejects the same refreshed ledger and ciphertext. -/
theorem checked_fully_refreshed_plan {bytes : ArtifactBytes.Bytes}
    {plan : ConfidentialTokenMintImpactPlan.Plan}
    (checked : ConfidentialTokenMintImpactPlan.check bytes = Bool.true)
    (decoded : ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree bytes) = .ok plan) :
    ∃ next, encode refreshedState.callee = some next ∧
      runPlan winnerState.callee plan refreshedInputs.arguments refreshedTape refreshedOutputs ctx =
        some (55, ⟨next, refreshedReads⟩) ∧
      runPlan winnerState.callee plan refreshedInputs.arguments (refreshedTape.set 6 (scalar 6))
        refreshedOutputs ctx = none := by
  rw [(ConfidentialTokenMintImpactPlan.check_sound checked).2] at decoded
  cases decoded
  refine ⟨(encode refreshedState.callee).getD [], ?_, ?_, ?_⟩ <;> with_unfolding_all rfl

open Lean in
run_cmd do
  let env ← getEnv
  for root in [``overflow_discards_staged_frame, ``refreshed_supply_preserves_winner_frame,
      ``fully_refreshed_offer_commits, ``checked_fully_refreshed_plan] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing mint failure frame theorem {root}"
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"{root}: {axioms}"

end OpenZeppelinPort.ConfidentialTokenMintFailureFrame
