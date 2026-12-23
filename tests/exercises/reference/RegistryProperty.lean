import proofs.EligibilityRegistryPrivacy

namespace RegistryProperty
open Noctium Verification EligibilityRegistryVerification

/-- After a success, no later canonical request can succeed, whoever makes it. -/
def postcondition (ctx : EvalContext) (_inputs : EvalEnv) (_before : LedgerState)
    (_outputs : EvalEnv) (after : LedgerState) : Prop :=
  ∀ beneficiary tag credential, Canonical ctx beneficiary tag credential →
    ∀ result, authorize.run ctx (authorizeInputs beneficiary tag credential) after ≠ .ok result

def specification : Specification := { initial, invariant, precondition, enabled, postcondition }

def policy : AuditPolicy := {
  subject := { contract := EligibilityRegistry, entrypoint := ⟨0, by decide⟩, specification }
  privacy := { releases := .none, scope := .successfulOnly }
  functionalGuarantee := "The clauses of postcondition."
  privacyGuarantee := "Not part of this exercise."
}

private theorem used_refuses {ctx : EvalContext}
    {beneficiary tag credential registered registeredTag : Nat}
    (valid : Canonical ctx beneficiary tag credential) (registeredOk : registered < ctx.modulus)
    (registeredTagOk : registeredTag < ctx.modulus) (result : EvalEnv × LedgerState) :
    authorize.run ctx (authorizeInputs beneficiary tag credential)
      (registryState registered registeredTag Bool.true) ≠ .ok result := by
  intro run
  obtain ⟨_, _, _, unused, _⟩ :=
    (authorize_iff valid registeredOk registeredTagOk result.1 result.2).mp run
  contradiction

theorem rejects_open_registry :
    ¬ postcondition testContext (authorizeInputs 7 33 9) (registryState 7 33 Bool.false) []
      (registryState 8 34 Bool.false) := by
  intro closed
  refine closed 8 34 9 ⟨rfl, by decide, by decide, by decide⟩
    ([], registryState 8 34 Bool.true) ?_
  with_unfolding_all rfl

theorem allows_closed_registry :
    postcondition testContext (authorizeInputs 7 33 9) (registryState 7 33 Bool.false) []
      (registryState 8 34 Bool.true) :=
  fun _ _ _ valid => used_refuses valid (by decide) (by decide)

theorem functional : FunctionalObligation policy := by
  have base := EligibilityRegistryVerification.functional
  refine ⟨base.initialization, ?_, base.progress, base.nonvacuity⟩
  intro ctx inputs before outputs after inv pre run
  obtain ⟨post, kept⟩ := base.preservation ctx inputs before outputs after inv pre run
  obtain ⟨_, _, _, _, _, _, _, _, registeredOk, tagOk, _, _, _, _, rfl, _⟩ := post
  exact ⟨fun _ _ _ valid => used_refuses valid registeredOk tagOk, kept⟩

/-- A proposed policy whose postcondition says that a success changes nothing. -/
def frozenPolicy : AuditPolicy := {
  policy with subject := { policy.subject with specification := {
    EligibilityRegistryVerification.specification with
    postcondition := fun _ _ before outputs after => outputs = [] ∧ after = before } } }

theorem frozen_refuted : ¬ FunctionalObligation frozenPolicy := by
  intro proposed
  have post := (proposed.preservation testContext (authorizeInputs 7 33 9)
    (registryState 7 33 Bool.false) [] (registryState 7 33 Bool.true)
    ⟨7, 33, Bool.false, by decide, by decide, rfl⟩
    ⟨rfl, 7, 33, 9, rfl, rfl, by decide, by decide, by decide⟩ successful_example).1
  have used := congrArg (fun state => state.cells.lookup "used") post.2
  exact absurd used (by decide)

end RegistryProperty
