import proofs.EligibilityRegistryPrivacy

/- Engineer B. The page docs/development/exercises/registry-property.md states the task.
Replace the body of `postcondition` and every `sorry`. Keep the rest. -/
namespace RegistryProperty
open Noctium Verification EligibilityRegistryVerification

def postcondition (_ctx : EvalContext) (_inputs : EvalEnv) (_before : LedgerState)
    (_outputs : EvalEnv) (_after : LedgerState) : Prop :=
  True

def specification : Specification := { initial, invariant, precondition, enabled, postcondition }

def policy : AuditPolicy := {
  subject := { contract := EligibilityRegistry, entrypoint := ⟨0, by decide⟩, specification }
  privacy := { releases := .none, scope := .successfulOnly }
  functionalGuarantee := "The clauses of postcondition."
  privacyGuarantee := "Not part of this exercise."
}

/-- A registry which someone else can still use must break the property. -/
theorem rejects_open_registry :
    ¬ postcondition testContext (authorizeInputs 7 33 9) (registryState 7 33 Bool.false) []
      (registryState 8 34 Bool.false) := by
  sorry

/-- The property concerns later requests, so a used registry satisfies it for any tag. -/
theorem allows_closed_registry :
    postcondition testContext (authorizeInputs 7 33 9) (registryState 7 33 Bool.false) []
      (registryState 8 34 Bool.true) := by
  sorry

theorem functional : FunctionalObligation policy := by
  sorry

/-- A colleague proposes this policy for the same operation. It has a mistake. -/
def frozenPolicy : AuditPolicy := {
  policy with subject := { policy.subject with specification := {
    EligibilityRegistryVerification.specification with
    postcondition := fun _ _ before outputs after => outputs = [] ∧ after = before } } }

theorem frozen_refuted : ¬ FunctionalObligation frozenPolicy := by
  sorry

end RegistryProperty
