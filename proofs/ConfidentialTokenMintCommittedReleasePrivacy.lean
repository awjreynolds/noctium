import proofs.ConfidentialTokenMintCommittedRelease

/-! Two-run policy for the committed mint claim and membership projection.
Each trace supplies the checked link and ledger inputs for its own reviewed
source attempt. Compare only the effective decision and the released fields.
Raw diagnostics, whole successor states and finality lie outside this view. -/
namespace OpenZeppelinPort.ConfidentialTokenMintCommittedRelease

open ConfidentialTokenMintPairRelease (Attempt result preview)
open ConfidentialTokenMintNativeObservers (Trace frame selected_exact decoded_link_exact)
open ConfidentialTokenMintRelease (release)

variable {a b : Attempt}

private theorem observe_by_decision (t : Trace a) :
    observe t =
      if (frame t).linked && (result a).isSome then
        (Bool.true, (preview a).map fun claim => (claim, release a.start.callee a.req.recipient))
      else (Bool.false, none) := by
  by_cases accepted : ((frame t).linked && (result a).isSome) = Bool.true
  · have gates := accepted
    simp only [Bool.and_eq_true] at gates
    obtain ⟨claim, evaluated, _⟩ := decoded_link_exact t gates.1
    have membership := congrArg (fun view => view.2.2) (selected_exact t gates.1)
    simp [observe, checkedRelease, accepted, claim, evaluated, membership, guard]
  · simp [observe, checkedRelease, accepted, guard]

/-- Two runs agree exactly when both refuse or both commit with the same
authorized claim and entering-state membership release. Different causes of
refusal produce the same view. Each successful membership includes recipient
and both prior presence bits. -/
theorem two_run_iff (left : Trace a) (right : Trace b) :
    observe left = observe right ↔
      let leftDecision := (frame left).linked && (result a).isSome
      let rightDecision := (frame right).linked && (result b).isSome
      leftDecision = rightDecision ∧
        (leftDecision = Bool.true →
          preview a = preview b ∧ release a.start.callee a.req.recipient =
            release b.start.callee b.req.recipient) := by
  rw [observe_by_decision left, observe_by_decision right]
  dsimp only
  by_cases leftAccepted : ((frame left).linked && (result a).isSome) = Bool.true
  · by_cases rightAccepted : ((frame right).linked && (result b).isSome) = Bool.true
    · have leftGates := leftAccepted
      have rightGates := rightAccepted
      simp only [Bool.and_eq_true] at leftGates rightGates
      obtain ⟨_, leftClaim, _⟩ := decoded_link_exact left leftGates.1
      obtain ⟨_, rightClaim, _⟩ := decoded_link_exact right rightGates.1
      simp [leftAccepted, rightAccepted, leftClaim, rightClaim]
    · simp [leftAccepted, rightAccepted]
  · by_cases rightAccepted : ((frame right).linked && (result b).isSome) = Bool.true
    · simp [leftAccepted, rightAccepted]
    · simp [leftAccepted, rightAccepted]

end OpenZeppelinPort.ConfidentialTokenMintCommittedRelease
