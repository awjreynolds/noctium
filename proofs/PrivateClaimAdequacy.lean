import proofs.PrivateClaimVerification

/-! An admitted fragment with no eligible call must fail the functional
obligation, even though its progress implication holds. -/
namespace Noctium.PrivateClaimAdequacy
open Verification PrivateClaimVerification

/-- The reviewed policy with an enabled predicate that no call satisfies. -/
def impossiblePolicy : AuditPolicy :=
  {policy with subject := {subject with specification :=
    {specification with enabled := fun _ _ _ => False}}}

theorem impossible_enabled_fails_nonvacuity : ¬ FunctionalObligation impossiblePolicy := by
  intro correctness
  obtain ⟨_, _, _, _, _, enabled⟩ := correctness.nonvacuity
  exact enabled

/-- Everything except reachability survives the change, so only the
nonvacuity field detects it. -/
theorem impossible_enabled_keeps_other_obligations :
    (∀ ctx inputs before outputs after, specification.invariant before →
      specification.precondition ctx inputs before →
      impossiblePolicy.subject.entry.run ctx inputs before = .ok (outputs, after) →
      specification.postcondition ctx inputs before outputs after ∧
        specification.invariant after) ∧
    (∀ ctx inputs before, impossiblePolicy.subject.specification.enabled ctx inputs before →
      ∃ outputs after, impossiblePolicy.subject.entry.run ctx inputs before =
        .ok (outputs, after)) :=
  ⟨functional.preservation, fun _ _ _ enabled => enabled.elim⟩

end Noctium.PrivateClaimAdequacy
