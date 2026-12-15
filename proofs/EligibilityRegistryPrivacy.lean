import proofs.EligibilityRegistryVerification

namespace Noctium.EligibilityRegistryVerification

open Verification

/-- For every successful invocation, the starting registry fixes the entire
public outcome. No equality of private credentials or hash injectivity is needed. -/
private theorem successful_outcome {ctx : EvalContext} {inputs outputs : EvalEnv}
    {registered tag : Nat} {used : _root_.Bool} {after : LedgerState}
    (registeredOk : registered < Field.modulus) (tagOk : tag < Field.modulus)
    (valid : precondition ctx inputs (registryState registered tag used))
    (success : authorize.run ctx inputs (registryState registered tag used) =
      .ok (outputs, after)) :
    authorize.run ctx inputs (registryState registered tag used) =
      .ok ([], registryState registered tag _root_.Bool.true) := by
  obtain ⟨modulus, beneficiary, suppliedTag, credential, rfl, canonical⟩ := valid
  rw [← modulus] at registeredOk tagOk
  obtain ⟨_, _, _, _, rfl, rfl⟩ :=
    (authorize_iff canonical registeredOk tagOk outputs after).mp success
  exact success

theorem privacy : PrivacyObligation policy := by
  intro left right leftAdmissible rightAdmissible equivalent _ covered
  rcases left with ⟨ctx, inputs, before⟩
  rcases right with ⟨otherCtx, otherInputs, otherBefore⟩
  obtain ⟨sameCtx, sameState, _⟩ := equivalent
  dsimp only at sameCtx sameState
  subst otherCtx otherBefore
  obtain ⟨inv, leftPre⟩ := leftAdmissible
  obtain ⟨_, rightPre⟩ := rightAdmissible
  change invariant before at inv
  obtain ⟨registered, tag, used, registeredOk, tagOk, rfl⟩ := inv
  obtain ⟨⟨outputs, after, leftOk⟩, ⟨otherOutputs, otherAfter, rightOk⟩⟩ := covered
  have l := successful_outcome (ctx := ctx) (inputs := inputs) (used := used)
    (outputs := outputs) (after := after) registeredOk tagOk leftPre leftOk
  have r := successful_outcome (ctx := ctx) (inputs := otherInputs) (used := used)
    (outputs := otherOutputs) (after := otherAfter) registeredOk tagOk rightPre rightOk
  exact l.trans r.symm

/-- Changing only the credential changes success to failure. Both inputs
are canonical and start from the same admissible state. -/
theorem all_outcomes_counterexample :
    ¬ PrivacyCorrect subject { releases := .none, scope := .allOutcomes } := by
  intro all
  let before := registryState 7 33 _root_.Bool.false
  let request := fun credential =>
    (⟨testContext, authorizeInputs 7 33 credential, before⟩ : Invocation)
  have admissible (credential : Nat) (bound : credential < Field.modulus) :
      subject.admissible (request credential) := by
    change invariant before ∧ precondition testContext (authorizeInputs 7 33 credential) before
    exact ⟨⟨7, 33, _root_.Bool.false, by decide, by decide, rfl⟩,
      rfl, 7, 33, credential, rfl, ⟨rfl, by decide, by decide, bound⟩⟩
  have same := all (request 9) (request 8)
    (admissible 9 (by decide)) (admissible 8 (by decide))
    ⟨rfl, rfl, rfl⟩ trivial trivial
  change authorize.run testContext (authorizeInputs 7 33 9) before =
    authorize.run testContext (authorizeInputs 7 33 8) before at same
  unfold before at same
  rw [successful_example, mismatched_credential_rejected] at same
  contradiction

#noctium_register_privacy privacy for policy
#print axioms privacy
#print axioms all_outcomes_counterexample

end Noctium.EligibilityRegistryVerification
