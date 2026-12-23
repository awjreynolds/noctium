import proofs.PrivateClaimNativePrivacy

/-! Submissions the corpus must reject. Each theorem compiles. -/
namespace ProofCorpusNegative.Claim
open Noctium Noctium.Verification Noctium.PrivateClaimVerification

/-- The success guarantee is replaced by `True`. -/
def weakPolicy : AuditPolicy :=
  {policy with subject := {subject with specification :=
    {specification with postcondition := fun _ _ _ _ _ => True}}}

theorem weakened_conclusion : FunctionalObligation weakPolicy :=
  ⟨functional.initialization,
    fun ctx inputs before outputs after invariant admitted run =>
      ⟨trivial, (functional.preservation ctx inputs before outputs after invariant admitted run).2⟩,
    functional.progress, functional.nonvacuity⟩

/-- No invocation is admitted, so any two admitted runs agree. -/
def emptyPolicy : AuditPolicy :=
  {policy with subject := {subject with specification :=
    {specification with precondition := fun _ _ _ => False}}}

theorem impossible_premise : PrivacyObligation emptyPolicy :=
  fun _ _ left _ _ _ _ => left.2.elim

axiom assumed : FunctionalObligation policy

theorem extra_axiom : FunctionalObligation policy := assumed

theorem unfinished : PrivacyObligation policy := by sorry

end ProofCorpusNegative.Claim
