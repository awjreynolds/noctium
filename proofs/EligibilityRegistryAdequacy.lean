import proofs.EligibilityRegistryPrivacy

namespace Noctium.EligibilityRegistryAdequacy

open Noctium.Verification
open Noctium.EligibilityRegistryVerification

/-- A mutant with no enabled invocation makes its progress implication
vacuous. -/
def impossibleEnabledSpecification : Specification :=
  { specification with enabled := fun _ _ _ => False }

def impossibleEnabledSubject : Subject :=
  { subject with specification := impossibleEnabledSpecification }

def impossibleEnabledPolicy : AuditPolicy :=
  { policy with subject := impossibleEnabledSubject }

theorem impossible_enabled_invalidates_nonvacuity :
    ¬ FunctionalObligation impossibleEnabledPolicy := by
  intro correctness
  rcases correctness.nonvacuity with
    ⟨_ctx, _inputs, _before, _initial, _precondition, enabled⟩
  change False at enabled
  exact enabled

theorem impossible_enabled_progress_is_vacuous :
    ∀ ctx inputs before,
      impossibleEnabledSpecification.invariant before →
      impossibleEnabledSpecification.precondition ctx inputs before →
      impossibleEnabledSpecification.enabled ctx inputs before →
      ∃ outputs after, impossibleEnabledSubject.entry.run ctx inputs before =
        .ok (outputs, after) := by
  intro ctx inputs before _invariant _precondition enabled
  change False at enabled
  exact False.elim enabled

def overbroadEnabledSpecification : Specification :=
  { specification with enabled := fun _ _ _ => True }

def overbroadEnabledSubject : Subject :=
  { subject with specification := overbroadEnabledSpecification }

def overbroadEnabledPolicy : AuditPolicy :=
  { policy with subject := overbroadEnabledSubject }

def wrongCredentialInputs : EvalEnv := authorizeInputs 7 33 8
def wrongCredentialBefore : LedgerState := registryState 7 33 _root_.Bool.false

def wrongCredentialInvocation : Invocation := {
  context := testContext
  inputs := wrongCredentialInputs
  state := wrongCredentialBefore
}

theorem wrong_credential_source_error :
    authorize.run testContext wrongCredentialInputs wrongCredentialBefore =
      .error "circuit constraint failed" := by
  simpa [wrongCredentialInputs, wrongCredentialBefore] using mismatched_credential_rejected

theorem wrong_credential_is_admissible : subject.admissible wrongCredentialInvocation := by
  change invariant wrongCredentialBefore ∧
    precondition testContext wrongCredentialInputs wrongCredentialBefore
  constructor
  · exact ⟨7, 33, _root_.Bool.false, by decide, by decide, rfl⟩
  · exact ⟨rfl, 7, 33, 8, rfl, ⟨rfl, by decide, by decide, by decide⟩⟩

/-- The overbroad progress domain includes the same admissible wrong credential
used by the all-outcomes privacy counterexample, although the actual source
entrypoint returns a circuit error for it. -/
theorem overbroad_progress_fails_for_admissible_wrong_credential :
    overbroadEnabledSpecification.invariant wrongCredentialBefore ∧
    overbroadEnabledSpecification.precondition testContext wrongCredentialInputs
      wrongCredentialBefore ∧
    overbroadEnabledSpecification.enabled testContext wrongCredentialInputs
      wrongCredentialBefore ∧
    ¬ ∃ outputs after,
      overbroadEnabledSubject.entry.run testContext wrongCredentialInputs
        wrongCredentialBefore = .ok (outputs, after) := by
  obtain ⟨invariantState, preconditionState⟩ := wrong_credential_is_admissible
  change invariant wrongCredentialBefore at invariantState
  change precondition testContext wrongCredentialInputs wrongCredentialBefore at preconditionState
  refine ⟨?_, ?_, trivial, ?_⟩
  · simpa [overbroadEnabledSpecification, specification] using invariantState
  · simpa [overbroadEnabledSpecification, specification] using preconditionState
  · rintro ⟨outputs, after, success⟩
    change authorize.run testContext wrongCredentialInputs wrongCredentialBefore =
      .ok (outputs, after) at success
    rw [wrong_credential_source_error] at success
    cases success

theorem overbroad_enabled_invalidates_progress :
    ¬ FunctionalObligation overbroadEnabledPolicy := by
  intro correctness
  obtain ⟨invariantState, preconditionState⟩ := wrong_credential_is_admissible
  change invariant wrongCredentialBefore at invariantState
  change precondition testContext wrongCredentialInputs wrongCredentialBefore at preconditionState
  have enabled : overbroadEnabledSpecification.enabled testContext
      wrongCredentialInputs wrongCredentialBefore := trivial
  obtain ⟨outputs, after, success⟩ := correctness.progress testContext
    wrongCredentialInputs wrongCredentialBefore invariantState preconditionState enabled
  change authorize.run testContext wrongCredentialInputs wrongCredentialBefore =
    .ok (outputs, after) at success
  rw [wrong_credential_source_error] at success
  cases success

/-- This statusless adapter fabricates an unchanged pair for every failed
source execution. It is a synthetic observer, not part of the reference
evaluator or native runtime. -/
def statuslessProjection (before : LedgerState) (outcome : Outcome) : EvalEnv × LedgerState :=
  match outcome with
  | .ok result => result
  | .error _ => ([], before)

def unchangedOnlyPostcondition (before : LedgerState) (observed : EvalEnv × LedgerState) : Prop :=
  observed.1 = [] ∧ observed.2 = before

theorem statusless_failure_is_not_the_real_postcondition :
    ¬ PrivacyCorrect subject { releases := .none, scope := .allOutcomes } ∧
    authorize.run testContext wrongCredentialInputs wrongCredentialBefore =
      .error "circuit constraint failed" ∧
    unchangedOnlyPostcondition wrongCredentialBefore
      (statuslessProjection wrongCredentialBefore
        (authorize.run testContext wrongCredentialInputs wrongCredentialBefore)) ∧
    ¬ postcondition testContext wrongCredentialInputs wrongCredentialBefore []
      wrongCredentialBefore := by
  refine ⟨all_outcomes_counterexample, wrong_credential_source_error, ?_, ?_⟩
  · rw [wrong_credential_source_error]
    exact ⟨rfl, rfl⟩
  · intro realPostcondition
    obtain ⟨_beneficiary, _tag, _credential, _inputsExact, _canonical,
      registeredBeneficiary, registeredTag, beforeExact, _beneficiaryCanonical,
      _tagCanonical, _oracle, _beneficiaryMatch, _tagMatch, _outputsEmpty,
      afterExact, _replay⟩ := realPostcondition
    have impossible : registryState registeredBeneficiary registeredTag _root_.Bool.false =
        registryState registeredBeneficiary registeredTag _root_.Bool.true :=
      beforeExact.symm.trans afterExact
    simp [registryState] at impossible

end Noctium.EligibilityRegistryAdequacy
