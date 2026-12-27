import proofs.PrivateClaimVerification

/- Engineer A. The page docs/development/exercises/claim-property.md states the task.
Replace the body of `postcondition` and every `sorry`. Keep the rest. -/
namespace ClaimProperty
open Noctium Verification PrivateClaimProofs
open PrivateClaimVerification (initial invariant precondition enabled)

def postcondition (_ctx : EvalContext) (_inputs : EvalEnv) (_before : LedgerState)
    (_outputs : EvalEnv) (_after : LedgerState) : Prop :=
  True

def specification : Specification := { initial, invariant, precondition, enabled, postcondition }

def policy : AuditPolicy := {
  subject := { contract := PrivateClaim, entrypoint := ⟨0, by decide⟩, specification }
  privacy := { releases := .none, scope := .successfulOnly }
  functionalGuarantee := "The clauses of postcondition."
  privacyGuarantee := "Not part of this exercise."
}

/-- Losing the earlier nullifier 5 must break the property. -/
theorem rejects_lost_nullifier :
    ¬ postcondition fixtureContext fixtureInputs (state 0 0 [(5, Bool.true)])
      [("nullifier", .native 0)] (state 0 0 [(0, Bool.true)]) := by
  sorry

/-- Changing the campaign must break the property. -/
theorem rejects_new_campaign :
    ¬ postcondition fixtureContext fixtureInputs (state 0 0 [])
      [("nullifier", .native 0)] (state 0 1 [(0, Bool.true)]) := by
  sorry

/-- The property must not depend on the order of the stored entries. -/
theorem allows_any_order :
    postcondition fixtureContext fixtureInputs (state 0 0 [(5, Bool.true)])
      [("nullifier", .native 0)] (state 0 0 [(5, Bool.true), (0, Bool.true)]) := by
  sorry

theorem functional : FunctionalObligation policy := by
  sorry

/-- A colleague proposes this policy for the same operation. It has a mistake. -/
def eagerPolicy : AuditPolicy := {
  policy with subject := { policy.subject with specification := {
    PrivateClaimVerification.specification with
    enabled := fun ctx inputs before => ∃ input leaf node values,
      inputs = inputEnvironment input ∧ CanonicalInputs ctx input ∧
      before = state input.root input.campaign values ∧ HashTrace ctx input leaf node } } }

theorem eager_refuted : ¬ FunctionalObligation eagerPolicy := by
  sorry

end ClaimProperty
