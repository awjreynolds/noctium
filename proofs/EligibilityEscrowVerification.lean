import proofs.EligibilityEscrow
import Noctium.Verification

namespace Noctium.EligibilityEscrowVerification

open Verification EligibilityEscrowProof

def initial (state : LedgerState) : Prop :=
  ∃ registered locked, registered < Field.modulus ∧ 0 < locked ∧ locked ≤ maxAmount ∧
    state = escrow registered locked 0 0

def invariant (state : LedgerState) : Prop :=
  ∃ registered locked credited payee,
    registered < Field.modulus ∧ payee < Field.modulus ∧ locked + credited ≤ maxAmount ∧
    (locked = 0 ∨ credited = 0) ∧ state = escrow registered locked credited payee

/-- Canonical arguments are admissible regardless of eligibility or funding. -/
def precondition (ctx : EvalContext) (arguments : EvalEnv) (_state : LedgerState) : Prop :=
  ∃ beneficiary tag credential,
    arguments = inputs beneficiary tag credential ∧ Canonical ctx beneficiary tag credential

def enabled (ctx : EvalContext) (arguments : EvalEnv) (state : LedgerState) : Prop :=
  ∃ beneficiary tag credential locked payee,
    arguments = inputs beneficiary tag credential ∧
    ctx.poseidon2 17 credential beneficiary = .ok tag ∧
    0 < locked ∧ locked ≤ maxAmount ∧ state = escrow tag locked 0 payee

def postcondition (ctx : EvalContext) (arguments : EvalEnv) (before : LedgerState)
    (outputs : EvalEnv) (after : LedgerState) : Prop :=
  ∃ beneficiary tag credential locked credited payee payout,
    arguments = inputs beneficiary tag credential ∧
    ctx.poseidon2 17 credential beneficiary = .ok tag ∧
    before = escrow tag locked credited payee ∧ 0 < locked ∧ credited = 0 ∧
    outputs = [] ∧ after = escrow tag 0 payout beneficiary ∧ payout = locked + credited ∧
    ∀ b t c, Canonical ctx b t c → ∀ result, release.run ctx (inputs b t c) after ≠ .ok result

def specification : Specification := { initial, invariant, precondition, enabled, postcondition }

def subject : Subject := {
  contract := EligibilityEscrow
  entrypoint := ⟨0, by decide⟩
  specification
}

def policy : AuditPolicy := {
  subject
  privacy := { releases := .none, scope := .successfulOnly }
  functionalGuarantee := "For canonical inputs and the modeled escrow state, successful release requires a matching credential oracle result and registered tag, positive funding, and zero prior credit. It moves the entire balance to the supplied beneficiary and prevents any subsequent canonical release."
  privacyGuarantee := "With the same public arguments, state, and context, successful canonical releases have identical outputs and final state."
}

theorem functional : FunctionalObligation policy := by
  constructor
  · intro before initialized
    obtain ⟨registered, locked, tagOk, _, funds, rfl⟩ := initialized
    exact ⟨registered, locked, 0, 0, tagOk, by decide, by simpa using funds, Or.inr rfl, rfl⟩
  · intro ctx arguments before outputs after invariantState pre success
    obtain ⟨registered, locked, credited, payee, tagOk, _, total, _, rfl⟩ := invariantState
    obtain ⟨beneficiary, tag, credential, rfl, canonical⟩ := pre
    have registeredOk : registered < ctx.modulus := by simpa [canonical.modulus] using tagOk
    have funds : locked ≤ maxAmount := by omega
    have previous : credited ≤ maxAmount := by omega
    have result := (release_iff canonical registeredOk funds previous payee outputs after).mp success
    have once := release_once canonical registeredOk funds previous success
    obtain ⟨oracle, rfl, nonzero, rfl, rfl, rfl⟩ := result
    constructor
    · exact ⟨beneficiary, registered, credential, locked, 0, payee, locked, rfl, oracle,
        rfl, Nat.pos_of_ne_zero nonzero, rfl, rfl, rfl, rfl, once.2⟩
    · refine ⟨registered, 0, locked, beneficiary, tagOk, ?_, by simpa using funds,
        Or.inl rfl, rfl⟩
      simpa [canonical.modulus] using canonical.beneficiary
  · intro ctx arguments before _invariant pre ready
    obtain ⟨b, t, c, canonicalArgs, canonical⟩ := pre
    obtain ⟨beneficiary, tag, credential, locked, payee, readyArgs, oracle, positive, funds, rfl⟩ := ready
    have argsMatch := canonicalArgs.symm.trans readyArgs
    simp [inputs] at argsMatch
    obtain ⟨rfl, rfl, rfl⟩ := argsMatch
    subst arguments
    exact ⟨[], escrow t 0 locked b,
      (release_iff canonical canonical.tag funds (Nat.zero_le _) payee [] _).mpr
        ⟨oracle, rfl, Nat.ne_of_gt positive, rfl, rfl, rfl⟩⟩
  · refine ⟨testContext, inputs 7 33 9, escrow 33 42 0 0, ?_, ?_, ?_⟩
    · exact ⟨33, 42, by decide, by decide, by decide, rfl⟩
    · exact ⟨7, 33, 9, rfl, ⟨rfl, by decide, by decide, by decide⟩⟩
    · exact ⟨7, 33, 9, 42, 0, rfl, rfl, by decide, by decide, rfl⟩

/-- This mutation enables a matching credential even after the full credit
has already been recorded. The prior credit is still an admissible state. -/
def credentialOnly (ctx : EvalContext) (arguments : EvalEnv) (state : LedgerState) : Prop :=
  ∃ beneficiary tag credential locked credited payee,
    arguments = inputs beneficiary tag credential ∧
    ctx.poseidon2 17 credential beneficiary = .ok tag ∧
    state = escrow tag locked credited payee

def credentialOnlyPolicy : AuditPolicy :=
  { policy with subject := { subject with specification := { specification with enabled := credentialOnly } } }

theorem credential_only_progress_rejected : ¬ FunctionalObligation credentialOnlyPolicy := by
  intro claimed
  have stateOk : invariant (escrow 33 0 42 7) :=
    ⟨33, 0, 42, 7, by decide, by decide, by decide, Or.inl rfl, rfl⟩
  have valid : Canonical testContext 7 33 9 := ⟨rfl, by decide, by decide, by decide⟩
  have argsOk : precondition testContext (inputs 7 33 9) (escrow 33 0 42 7) :=
    ⟨7, 33, 9, rfl, valid⟩
  have enabledAfter : credentialOnly testContext (inputs 7 33 9) (escrow 33 0 42 7) :=
    ⟨7, 33, 9, 0, 42, 7, rfl, rfl, rfl⟩
  obtain ⟨outputs, after, accepted⟩ :=
    claimed.progress testContext (inputs 7 33 9) (escrow 33 0 42 7) stateOk argsOk enabledAfter
  exact (release_once valid (by decide) (by decide) (by decide) funded_example).2
    7 33 9 valid (outputs, after) accepted

/-- The actual input declarations determine the public arguments used by
the observer. The credential is absent from this projection. -/
private theorem public_arguments (beneficiary tag credential : Nat) :
    subject.publicInputs (inputs beneficiary tag credential) =
      [("beneficiary", some (.native beneficiary)), ("tag", some (.native tag))] := by
  with_unfolding_all rfl

/-- Given the same public arguments and initial ledger, two successful
requests have the same full public outcome for any supplied oracle. -/
theorem privacy : PrivacyObligation policy := by
  intro left right leftAdmissible rightAdmissible equivalent _ covered
  rcases left with ⟨ctx, leftInputs, before⟩
  rcases right with ⟨otherCtx, rightInputs, otherBefore⟩
  obtain ⟨sameContext, sameState, samePublic⟩ := equivalent
  dsimp only at sameContext sameState samePublic
  subst otherCtx otherBefore
  obtain ⟨inv, leftPre⟩ := leftAdmissible
  obtain ⟨_, rightPre⟩ := rightAdmissible
  obtain ⟨registered, locked, credited, payee, tagOk, _, total, _, rfl⟩ := inv
  obtain ⟨b, t, c, rfl, leftValid⟩ := leftPre
  obtain ⟨otherB, otherT, otherC, rfl, rightValid⟩ := rightPre
  change subject.publicInputs (inputs b t c) =
    subject.publicInputs (inputs otherB otherT otherC) at samePublic
  rw [public_arguments, public_arguments] at samePublic
  simp at samePublic
  obtain ⟨rfl, rfl⟩ := samePublic
  obtain ⟨⟨outputs, after, leftOk⟩, ⟨otherOutputs, otherAfter, rightOk⟩⟩ := covered
  have modulus : ctx.modulus = Field.modulus := leftValid.modulus
  have registeredOk : registered < ctx.modulus := by rwa [modulus]
  have funds : locked ≤ maxAmount := by omega
  have previous : credited ≤ maxAmount := by omega
  obtain ⟨_, _, _, _, rfl, rfl⟩ :=
    (release_iff leftValid registeredOk funds previous payee outputs after).mp leftOk
  obtain ⟨_, _, _, _, rfl, rfl⟩ :=
    (release_iff rightValid registeredOk funds previous payee otherOutputs otherAfter).mp rightOk
  exact leftOk.trans rightOk.symm

/-- This test double maps credentials 9 and 11 to the same oracle input.
The doubled witness exercises success equivalence without claiming a
collision of the native hash. -/
private def observationContext : EvalContext :=
  { testContext with
    poseidon2 := fun domain credential beneficiary =>
      testContext.poseidon2 domain (if credential = 11 then 9 else credential) beneficiary }

private def fundedRequest (beneficiary credential : Nat) : Invocation :=
  ⟨observationContext, inputs beneficiary 33 credential, escrow 33 42 0 0⟩

private theorem funded_admissible (beneficiary credential : Nat)
    (beneficiaryOk : beneficiary < Field.modulus) (credentialOk : credential < Field.modulus) :
    subject.admissible (fundedRequest beneficiary credential) := by
  exact ⟨⟨33, 42, 0, 0, by decide, by decide, by decide, Or.inr rfl, rfl⟩,
    beneficiary, 33, credential, rfl,
    ⟨rfl, beneficiaryOk, show 33 < Field.modulus by decide, credentialOk⟩⟩

theorem distinct_successful_credentials :
    subject.admissible (fundedRequest 7 9) ∧ subject.admissible (fundedRequest 7 11) ∧
    subject.publicEquivalent (fundedRequest 7 9) (fundedRequest 7 11) ∧
    (fundedRequest 7 9).inputs ≠ (fundedRequest 7 11).inputs ∧
    subject.execute (fundedRequest 7 9) = .ok ([], escrow 33 0 42 7) ∧
    subject.execute (fundedRequest 7 11) = .ok ([], escrow 33 0 42 7) := by
  refine ⟨funded_admissible 7 9 (by decide) (by decide),
    funded_admissible 7 11 (by decide) (by decide), ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · decide
  · with_unfolding_all rfl
  · with_unfolding_all rfl

private theorem wrong_credential_refuses :
    subject.execute (fundedRequest 7 8) = .error "circuit constraint failed" := by
  with_unfolding_all rfl

/-- Changing only the private credential changes success into refusal
under the same observer, context, state, and admissibility predicate. -/
def allOutcomesPolicy : AuditPolicy :=
  { policy with privacy := { releases := .none, scope := .allOutcomes }
                privacyGuarantee := "All admissible publicly equivalent releases have identical outcomes." }

theorem all_outcomes_rejected : ¬ PrivacyObligation allOutcomesPolicy := by
  intro claimed
  have observed := claimed (fundedRequest 7 9) (fundedRequest 7 8)
    (funded_admissible 7 9 (by decide) (by decide))
    (funded_admissible 7 8 (by decide) (by decide))
    ⟨rfl, rfl, rfl⟩ trivial trivial
  change subject.execute (fundedRequest 7 9) = subject.execute (fundedRequest 7 8) at observed
  rw [distinct_successful_credentials.2.2.2.2.1, wrong_credential_refuses] at observed
  cases observed

/-- Changing the public beneficiary changes the public payee even with the
same registered tag and initial ledger. The credential compensates in the
test oracle to keep the altered request eligible. -/
theorem public_beneficiary_control :
    subject.admissible (fundedRequest 8 8) ∧
    ¬ subject.publicEquivalent (fundedRequest 7 9) (fundedRequest 8 8) ∧
    subject.execute (fundedRequest 8 8) = .ok ([], escrow 33 0 42 8) := by
  refine ⟨funded_admissible 8 8 (by decide) (by decide), ?_, ?_⟩
  · rintro ⟨_, _, samePublic⟩
    change subject.publicInputs (inputs 7 33 9) = subject.publicInputs (inputs 8 33 8) at samePublic
    rw [public_arguments, public_arguments] at samePublic
    cases samePublic
  · with_unfolding_all rfl

#noctium_register_functional functional for policy
#noctium_register_privacy privacy for policy
#noctium_source_proof_coverage EligibilityEscrow
#print axioms functional
#print axioms credential_only_progress_rejected
#print axioms privacy
#print axioms distinct_successful_credentials
#print axioms all_outcomes_rejected
#print axioms public_beneficiary_control

end Noctium.EligibilityEscrowVerification
