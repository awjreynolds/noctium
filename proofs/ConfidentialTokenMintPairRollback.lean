import proofs.ConfidentialTokenMintPairExamples

/-! A failed callee mint cannot leave the reviewed caller update or intent ID
committed. The review, entering snapshot, and host decision remain supplied
boundary inputs, as in the two-call projection. -/

namespace OpenZeppelinPort.ConfidentialTokenMintPairRollback

open Noctium Noctium.Verification AtomicPair
open OpenZeppelinPort.ConfidentialTokenMintCaller
open OpenZeppelinPort.ConfidentialTokenMintPair
open OpenZeppelinPort.ConfidentialTokenMintPairExamples
open ConfidentialTokenMintInputCompleteness (Inputs)
open ConfidentialTokenMintSupply (mintEntry)

section Generic

variable {r : Review} {id : IntentId} {ctx : EvalContext}
    {intent : Intent} {req : Request} {i : Inputs}
    {s : Snapshot LedgerState LedgerState}
    {claim : Claim} {callerNext : LedgerState} {diagnostic : String}

/-- With review admission, a fresh ID, and a source caller that emitted the
matching claim, an error from the actual mint entry rejects the whole pair.
The result includes both failure to commit and unchanged settled state. -/
theorem reviewed_callee_failure_rolls_back
    (admitted : r.admits id intent = Bool.true)
    (fresh : id ∉ s.spent)
    (sameInputs : agrees intent req i = Bool.true)
    (callerSucceeded : run ctx (fun _ => .ok ()) req s.caller =
      .ok (claim, callerNext))
    (claimMatches : matchesClaim ctx intent i claim = Bool.true)
    (mintFailed : mintEntry.run ctx i.source s.callee = .error diagnostic) :
    commit (pair ctx intent req i) id Bool.true s = none ∧
      applyReviewed r id Bool.true ctx intent req i s = s ∧
      id ∉ (applyReviewed r id Bool.true ctx intent req i s).spent := by
  have noCommit : commit (pair ctx intent req i) id Bool.true s = none := by
    cases h : commit (pair ctx intent req i) id Bool.true s with
    | none => rfl
    | some next =>
      obtain ⟨_, _, _, _, _, minted⟩ := calls h
      rw [mintFailed] at minted
      cases minted
  have first : (pair ctx intent req i).first s.caller = some (claim, callerNext) := by
    simp only [pair]
    rw [callerSucceeded]
    rfl
  have second : (pair ctx intent req i).second claim s.callee = none := by
    simp only [pair]
    rw [sameInputs, claimMatches]
    simp only [Bool.true_and, ↓reduceIte, mintFailed]
    rfl
  have settled := callee_failure (pair ctx intent req i) (id := id)
    (accepted := Bool.true) first second
  have reviewedSettled : applyReviewed r id Bool.true ctx intent req i s = s := by
    simpa [applyReviewed, admitted] using settled
  exact ⟨noCommit, reviewedSettled, by simpa [reviewedSettled] using fresh⟩

end Generic

/-- The overflow fixture reaches the callee after a successful caller call,
with the reviewed identifier fresh and every premise of the generic rollback
theorem true at once. -/
theorem reviewed_overflow_is_nonvacuous :
    reviewed.admits identifier intent = Bool.true ∧
    identifier ∉ fullSupply.spent ∧
    agrees intent request inputs = Bool.true ∧
    run ctx (fun _ => .ok ()) request fullSupply.caller =
      .ok (claim, after.caller) ∧
    matchesClaim ctx intent inputs claim = Bool.true ∧
    mintEntry.run ctx inputs.source fullSupply.callee =
      .error "scalar conversion exceeds unsigned bound" ∧
    commit (pair ctx intent request inputs) identifier Bool.true fullSupply = none ∧
    applyReviewed reviewed identifier Bool.true ctx intent request inputs fullSupply =
      fullSupply ∧
    identifier ∉
      (applyReviewed reviewed identifier Bool.true ctx intent request inputs fullSupply).spent := by
  have callerSucceeded : run ctx (fun _ => .ok ()) request fullSupply.caller =
      .ok (claim, after.caller) := by
    simpa [fullSupply] using source_calls.2.2.1
  have mintFailed : mintEntry.run ctx inputs.source fullSupply.callee =
      .error "scalar conversion exceeds unsigned bound" := callee_overflow.2.1
  have rollback := reviewed_callee_failure_rolls_back
    (r := reviewed) (id := identifier) (ctx := ctx) (intent := intent)
    (req := request) (i := inputs) (s := fullSupply)
    (claim := claim) (callerNext := after.caller)
    (diagnostic := "scalar conversion exceeds unsigned bound")
    (by decide) (by decide) (by decide) callerSucceeded (by decide) mintFailed
  exact ⟨by decide, by decide, by decide, callerSucceeded, by decide, mintFailed,
    rollback.1, rollback.2.1, rollback.2.2⟩

end OpenZeppelinPort.ConfidentialTokenMintPairRollback
