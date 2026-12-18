import proofs.BoundedScalarsPolicyBridge

namespace Noctium.BoundedScalarsPolicyControls
open Lean Verification NativeRelation BoundedScalarsVerification BoundedScalarsPolicyBridge

run_cmd do
  let env ← getEnv
  for root in [``soundness, ``completeness, ``rejected, ``progress, ``public_transcript] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing policy bridge theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def request (expected left right old : Nat) : Invocation :=
  ⟨context, inputEnvironment ⟨expected, left, right⟩, state old⟩

variable {plan call : ArtifactBytes.Bytes} (checked : BoundedScalarsOperation.certifiedBytes plan call)
    (hash : Hash) (decoded : NativeRelationJson.ScalarCall) (w : Assignment) (groups : List (List Scalar))

include checked in
example : ∃ target assignment transcript,
    Accepted call hash (request 510 255 255 0) target assignment transcript ∧
    OutcomeMatches plan (request 510 255 255 0) [("result", .uint 510 510)] (state 510)
      target assignment transcript := by
  apply completeness checked hash
  · exact ⟨⟨0, by decide, rfl⟩, rfl, ⟨510, 255, 255⟩, rfl, by decide, by decide, by decide⟩
  · exact apply_runs_when_enabled ⟨510, 255, 255⟩ (by decide) (by decide) (by decide)

include checked in
example : ¬ Accepted call hash (request 509 255 255 0) decoded w groups := by
  apply rejected checked _ (reason := "circuit constraint failed")
  · with_unfolding_all rfl
  · exact ⟨⟨0, by decide, rfl⟩, rfl, ⟨509, 255, 255⟩, rfl, by decide, by decide, by decide⟩

include checked in
example : ¬ Accepted call hash (request 510 255 255 1) decoded w groups := by
  apply rejected checked _ (reason := "state transition guard failed")
  · with_unfolding_all rfl
  · exact ⟨⟨1, by decide, rfl⟩, rfl, ⟨510, 255, 255⟩, rfl, by decide, by decide, by decide⟩

-- Reject a mathematically valid sum with an out-of-domain private operand.
example : ¬ policy.subject.admissible (request 256 256 0 0) := by
  rintro ⟨_, _, input, eq, _, bound, _⟩
  have left : 256 = input.left := by
    simp [request, inputEnvironment] at eq
    exact eq.2.1
  omega

example : ¬ policy.subject.admissible (request 1 1 0 511) := by
  rintro ⟨⟨old, bound, eq⟩, _⟩
  have value : 511 = old := by
    simpa [request, state] using congrArg LedgerState.cells eq
  omega

-- Changing only the private right operand changes the success bit.
-- The registered privacy scope excludes this pair even though both inputs
-- are admissible and the public invocation is unchanged.
include checked in
example :
    let a := request 3 1 2 0
    let b := request 3 1 1 0
    policy.subject.publicEquivalent a b ∧
    (∃ target assignment transcript, Accepted call hash a target assignment transcript) ∧
    (¬ Accepted call hash b decoded w groups) ∧
    ¬ policy.privacy.scope.covers (policy.subject.execute a) (policy.subject.execute b) := by
  intro a b
  have left : policy.subject.admissible a :=
    ⟨⟨0, by decide, rfl⟩, rfl, ⟨3, 1, 2⟩, rfl, by decide, by decide, by decide⟩
  have right : policy.subject.admissible b :=
    ⟨⟨0, by decide, rfl⟩, rfl, ⟨3, 1, 1⟩, rfl, by decide, by decide, by decide⟩
  have failed : policy.subject.execute b = .error "circuit constraint failed" := by
    with_unfolding_all rfl
  refine ⟨⟨rfl, rfl, rfl⟩, progress checked hash left ?_, rejected checked right failed, ?_⟩
  · exact ⟨rfl, ⟨3, 1, 2⟩, rfl, rfl, by decide, by decide⟩
  · rw [failed]
    simp [policy, ObservationScope.covers]

-- Same public expected value, distinct private inputs. Both calls must have
-- witnesses with equal transcripts. A single assignment cannot serve both.
include checked in
example : ∃ target first second transcript,
    Accepted call hash (request 3 1 2 0) target first transcript ∧
    Accepted call hash (request 3 2 1 0) target second transcript ∧ first ≠ second := by
  have left : policy.subject.admissible (request 3 1 2 0) :=
    ⟨⟨0, by decide, rfl⟩, rfl, ⟨3, 1, 2⟩, rfl, by decide, by decide, by decide⟩
  have right : policy.subject.admissible (request 3 2 1 0) :=
    ⟨⟨0, by decide, rfl⟩, rfl, ⟨3, 2, 1⟩, rfl, by decide, by decide, by decide⟩
  obtain ⟨target, first, transcript, a⟩ := progress checked hash left
    ⟨rfl, ⟨3, 1, 2⟩, rfl, rfl, by decide, by decide⟩
  obtain ⟨other, second, otherGroups, b⟩ := progress checked hash right
    ⟨rfl, ⟨3, 2, 1⟩, rfl, rfl, by decide, by decide⟩
  have sameTarget := Except.ok.inj (b.1.symm.trans a.1)
  have sameGroups := (public_transcript checked left right ⟨rfl, rfl, rfl⟩ a b).2
  subst other otherGroups
  refine ⟨target, first, second, transcript, a, b, ?_⟩
  intro same
  subst second
  obtain ⟨_, x, _, hx, _, satX⟩ := a
  obtain ⟨_, y, _, hy, _, satY⟩ := b
  simp [request, inputEnvironment] at hx hy
  have crossed := satX.privateInputs.symm.trans satY.privateInputs
  rw [BoundedScalarsRelation.streams, BoundedScalarsRelation.streams,
    ← hx.2.1, ← hx.2.2, ← hy.2.1, ← hy.2.2] at crossed
  exact (by decide : [scalar 1, scalar 2] ≠ [scalar 2, scalar 1]) crossed

end Noctium.BoundedScalarsPolicyControls
