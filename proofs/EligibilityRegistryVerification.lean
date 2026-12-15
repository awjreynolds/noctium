import proofs.EligibilityEscrowComposition
import Noctium.Verification

namespace Noctium.EligibilityRegistryVerification

open Verification

def authorize : Entrypoint := EligibilityRegistry.entrypoints[0]'(by decide)

def authorizeInputs (beneficiary tag credential : Nat) : EvalEnv :=
  [("beneficiary", .native beneficiary), ("tag", .native tag),
    ("credential", .native credential)]

def registryState (beneficiary tag : Nat) (used : _root_.Bool) : LedgerState := {
  cells := [("used", .bool used), ("eligibilityTag", .native tag),
    ("eligibleBeneficiary", .native beneficiary)]
}

structure Canonical (ctx : EvalContext) (beneficiary tag credential : Nat) : Prop where
  modulus : ctx.modulus = Field.modulus
  beneficiary : beneficiary < ctx.modulus
  tag : tag < ctx.modulus
  credential : credential < ctx.modulus

theorem sourceOperation :
    authorize.name = "authorize" ∧
    authorize.span = ⟨"examples/EligibilityEscrowComposition.lean", 19, 3⟩ ∧
    authorize.effectSpans =
      [⟨"examples/EligibilityEscrowComposition.lean", 20, 5⟩,
       ⟨"examples/EligibilityEscrowComposition.lean", 21, 5⟩,
       ⟨"examples/EligibilityEscrowComposition.lean", 22, 5⟩,
       ⟨"examples/EligibilityEscrowComposition.lean", 23, 5⟩,
       ⟨"examples/EligibilityEscrowComposition.lean", 24, 5⟩,
       ⟨"examples/EligibilityEscrowComposition.lean", 25, 5⟩,
       ⟨"examples/EligibilityEscrowComposition.lean", 26, 5⟩] ∧
    Disclosure.entrypoint authorize = .ok () := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl⟩

private theorem circuit_result (valid : Canonical ctx beneficiary tag credential)
    (outputs : EvalEnv) :
    authorize.circuit.run ctx (authorizeInputs beneficiary tag credential) = .ok outputs ↔
      ctx.poseidon2 17 credential beneficiary = .ok tag ∧ outputs = [] := by
  have validated : authorize.circuit.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [valid.modulus]
    with_unfolding_all rfl
  have domain : ¬ ctx.modulus ≤ 17 := by rw [valid.modulus]; decide
  unfold Circuit.run
  rw [validated]
  simp! [authorize, EligibilityRegistry, authorizeEligibility, authorizeInputs,
    uniqueNames, Value.as, Expr.eval, canonical_eq, valid.beneficiary, valid.tag,
    valid.credential, domain, sameValue_native_eq, runConstraints, Except.pure,
    Except.bind, Bind.bind, Pure.pure,
    show ["beneficiary", "tag", "credential"].eraseDups.length = 3 by decide]
  cases hash : ctx.poseidon2 17 credential beneficiary with
  | error message => simp [Except.bind]
  | ok digest =>
    by_cases matched : digest = tag
    · subst digest
      simp [Except.bind, Nat.not_le.mpr valid.tag]
    · by_cases large : ctx.modulus ≤ digest <;>
        simp [Except.bind, large, matched, beq_eq_false_iff_ne.mpr matched]

set_option maxHeartbeats 1000000 in
private theorem effects_result (valid : Canonical ctx beneficiary tag credential)
    (legacy : ctx.pagedBindings = []) (v2 : ctx.pagedBindingsV2 = [])
    (registeredBeneficiaryOk : registeredBeneficiary < ctx.modulus)
    (registeredTagOk : registeredTag < ctx.modulus) :
    runEffectsWithGuardsAndEnv ctx authorize.effects authorize.effectGuards
      (authorizeInputs beneficiary tag credential)
      (registryState registeredBeneficiary registeredTag used) =
      if registeredBeneficiary = beneficiary ∧ registeredTag = tag ∧ used = _root_.Bool.false then
        .ok ([ ("spent", .bool used), ("registeredTag", .native registeredTag),
          ("registeredBeneficiary", .native registeredBeneficiary) ] ++
          authorizeInputs beneficiary tag credential,
          registryState registeredBeneficiary registeredTag _root_.Bool.true)
      else .error "state transition guard failed" := by
  have effects : ∀ env ledger,
      runEffectsWithGuardsAndEnv ctx authorize.effects authorize.effectGuards env ledger =
        runEffectsWithEnv ctx authorize.effects env ledger := by intros; rfl
  rw [effects]
  have doneEffects : ∀ env state, runEffectsWithEnv ctx [] env state = .ok (env, state) := by
    intros; rfl
  by_cases beneficiaryMatches : registeredBeneficiary = beneficiary <;>
    by_cases tagMatches : registeredTag = tag <;>
    by_cases unused : used = _root_.Bool.false <;>
    simp! [authorize, EligibilityRegistry, authorizeInputs, registryState,
      SourceEffects.runEffectsWithEnv_cons_unpaged ctx legacy v2, doneEffects,
      runEffectWithEnv, Expr.eval, Value.as, Value.pack, canonical_eq,
      sameValue_native_eq, valid.beneficiary, valid.tag, valid.credential,
      registeredBeneficiaryOk, registeredTagOk, Nat.not_le.mpr valid.beneficiary,
      Nat.not_le.mpr valid.tag, Nat.not_le.mpr valid.credential,
      Nat.not_le.mpr registeredBeneficiaryOk, Nat.not_le.mpr registeredTagOk,
      updateAssoc, legacy, v2, beq_eq_false_iff_ne, Except.pure, Except.bind,
      Bind.bind, Pure.pure, beneficiaryMatches, tagMatches, unused] <;> try rfl

/-- Successful execution of the actual source entrypoint proves the private
credential check, both registry matches, and the unused bit. No authorization
predicate appears in the canonical input precondition. -/
theorem authorize_iff (valid : Canonical ctx beneficiary tag credential)
    (registeredBeneficiaryOk : registeredBeneficiary < ctx.modulus)
    (registeredTagOk : registeredTag < ctx.modulus) (outputs : EvalEnv) (after : LedgerState) :
    authorize.run ctx (authorizeInputs beneficiary tag credential)
        (registryState registeredBeneficiary registeredTag used) = .ok (outputs, after) ↔
      ctx.poseidon2 17 credential beneficiary = .ok tag ∧
      registeredBeneficiary = beneficiary ∧ registeredTag = tag ∧ used = _root_.Bool.false ∧
      outputs = [] ∧ after = registryState registeredBeneficiary registeredTag _root_.Bool.true := by
  unfold Entrypoint.run
  rw [sourceOperation.2.2.2]
  cases execution : authorize.circuit.run ctx (authorizeInputs beneficiary tag credential) with
  | error message =>
    have rejected : ctx.poseidon2 17 credential beneficiary ≠ .ok tag := by
      intro eligible
      have accepted := (circuit_result valid []).mpr ⟨eligible, rfl⟩
      rw [execution] at accepted
      contradiction
    simp [rejected, Bind.bind, Except.bind]
  | ok publicOutputs =>
    obtain ⟨eligible, rfl⟩ := (circuit_result valid publicOutputs).mp execution
    let bound := {ctx with
      pagedBindings := authorize.pagedBindings
      pagedBindingsV2 := authorize.pagedBindingsV2}
    have boundValid : Canonical bound beneficiary tag credential :=
      ⟨valid.modulus, valid.beneficiary, valid.tag, valid.credential⟩
    change ((do
        let (_, next) ← runEffectsWithGuardsAndEnv bound authorize.effects authorize.effectGuards
          (authorizeInputs beneficiary tag credential)
          (registryState registeredBeneficiary registeredTag used)
        pure ([], next)) : Except String (EvalEnv × LedgerState)) = .ok (outputs, after) ↔ _
    rw [effects_result boundValid rfl rfl registeredBeneficiaryOk registeredTagOk]
    split
    · rename_i holds
      simp [eligible, holds.1, holds.2.1, holds.2.2, Bind.bind, Except.bind,
        Except.pure, Pure.pure, eq_comm]
    · rename_i failed
      simp only [Except.bind, Bind.bind, reduceCtorEq, false_iff]
      rintro ⟨_, hBeneficiary, hTag, hUsed, _, _⟩
      exact failed ⟨hBeneficiary, hTag, hUsed⟩

theorem replay_failure (valid : Canonical ctx beneficiary tag credential)
    (registeredBeneficiaryOk : registeredBeneficiary < ctx.modulus)
    (registeredTagOk : registeredTag < ctx.modulus)
    (oracle : ctx.poseidon2 17 credential beneficiary = .ok tag) :
    authorize.run ctx (authorizeInputs beneficiary tag credential)
        (registryState registeredBeneficiary registeredTag _root_.Bool.true) =
      .error "state transition guard failed" := by
  unfold Entrypoint.run
  rw [sourceOperation.2.2.2]
  have circuitOk := (circuit_result valid []).mpr ⟨oracle, rfl⟩
  rw [circuitOk]
  let bound := {ctx with
    pagedBindings := authorize.pagedBindings
    pagedBindingsV2 := authorize.pagedBindingsV2}
  have boundValid : Canonical bound beneficiary tag credential :=
    ⟨valid.modulus, valid.beneficiary, valid.tag, valid.credential⟩
  change ((do
      let (_, next) ← runEffectsWithGuardsAndEnv bound authorize.effects authorize.effectGuards
        (authorizeInputs beneficiary tag credential)
        (registryState registeredBeneficiary registeredTag _root_.Bool.true)
      pure ([], next)) : Except String (EvalEnv × LedgerState)) = _
  rw [effects_result boundValid rfl rfl registeredBeneficiaryOk registeredTagOk]
  simp [Except.bind, Bind.bind]

def initial (state : LedgerState) : Prop :=
  ∃ beneficiary tag, beneficiary < Field.modulus ∧ tag < Field.modulus ∧
    state = registryState beneficiary tag _root_.Bool.false

def invariant (state : LedgerState) : Prop :=
  ∃ beneficiary tag used, beneficiary < Field.modulus ∧ tag < Field.modulus ∧
    state = registryState beneficiary tag used

/-- Canonical input shape only. Registration and one-time eligibility come
from the invariant and successful source execution. -/
def precondition (ctx : EvalContext) (inputs : EvalEnv) (_state : LedgerState) : Prop :=
  ctx.modulus = Field.modulus ∧
    ∃ beneficiary tag credential,
      inputs = authorizeInputs beneficiary tag credential ∧
      Canonical ctx beneficiary tag credential

def enabled (ctx : EvalContext) (inputs : EvalEnv) (state : LedgerState) : Prop :=
  ∃ beneficiary tag credential registeredBeneficiary registeredTag,
    inputs = authorizeInputs beneficiary tag credential ∧
    Canonical ctx beneficiary tag credential ∧
    state = registryState registeredBeneficiary registeredTag _root_.Bool.false ∧
    registeredBeneficiary < ctx.modulus ∧ registeredTag < ctx.modulus ∧
    ctx.poseidon2 17 credential beneficiary = .ok tag ∧
    registeredBeneficiary = beneficiary ∧ registeredTag = tag

def postcondition (ctx : EvalContext) (inputs : EvalEnv) (before : LedgerState)
    (outputs : EvalEnv) (after : LedgerState) : Prop :=
  ∃ beneficiary tag credential,
    inputs = authorizeInputs beneficiary tag credential ∧
    Canonical ctx beneficiary tag credential ∧
    ∃ registeredBeneficiary registeredTag,
      before = registryState registeredBeneficiary registeredTag _root_.Bool.false ∧
      registeredBeneficiary < ctx.modulus ∧ registeredTag < ctx.modulus ∧
      ctx.poseidon2 17 credential beneficiary = .ok tag ∧
      registeredBeneficiary = beneficiary ∧ registeredTag = tag ∧
      outputs = [] ∧ after = registryState registeredBeneficiary registeredTag _root_.Bool.true ∧
      authorize.run ctx inputs after = .error "state transition guard failed"

def specification : Specification := { initial, invariant, precondition, enabled, postcondition }

def testContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun domain secret recipient => .ok (domain + secret + recipient)
}

def subject : Subject := {
  contract := EligibilityRegistry
  entrypoint := ⟨0, by decide⟩
  specification
}

def policy : AuditPolicy := {
  subject
  privacy := { releases := .none, scope := .successfulOnly }
  functionalGuarantee := "For canonical source inputs and canonical registered state, every successful authorize execution proves the credential oracle result, exact beneficiary and tag registration matches, an unused state bit, a single transition to used, and rejection of replay."
  privacyGuarantee := "Under the same public state and context, successful canonical authorizations have identical outputs and final state. Failure outcomes are outside this claim."
}

theorem subject_entry : subject.entry = authorize := by rfl

theorem functional : FunctionalObligation policy := by
  constructor
  · intro before initialState
    obtain ⟨beneficiary, tag, beneficiaryOk, tagOk, rfl⟩ := initialState
    exact ⟨beneficiary, tag, _root_.Bool.false, beneficiaryOk, tagOk, rfl⟩
  · intro ctx inputs before outputs after invariantState pre success
    obtain ⟨registeredBeneficiary, registeredTag, used, registeredBeneficiaryOk,
      registeredTagOk, beforeEq⟩ := invariantState
    subst before
    obtain ⟨modulus, beneficiary, tag, credential, inputsEq, valid⟩ := pre
    subst inputs
    have registeredBeneficiaryCanonical : registeredBeneficiary < ctx.modulus := by
      simpa [modulus] using registeredBeneficiaryOk
    have registeredTagCanonical : registeredTag < ctx.modulus := by
      simpa [modulus] using registeredTagOk
    have auth := (authorize_iff valid registeredBeneficiaryCanonical registeredTagCanonical
      outputs after).mp success
    obtain ⟨oracle, beneficiaryMatch, tagMatch, unused, outputsEmpty, stateAfter⟩ := auth
    subst registeredBeneficiary registeredTag used
    subst outputs after
    refine ⟨?_, ?_⟩
    · refine ⟨beneficiary, tag, credential, rfl, valid, beneficiary, tag, rfl,
        valid.beneficiary, valid.tag, oracle, rfl, rfl, rfl, rfl,
        replay_failure valid valid.beneficiary valid.tag oracle⟩
    · refine ⟨beneficiary, tag, _root_.Bool.true, ?_, ?_, rfl⟩
      · simpa [modulus] using valid.beneficiary
      · simpa [modulus] using valid.tag
  · intro ctx inputs before _invariant _pre enabledState
    obtain ⟨beneficiary, tag, credential, registeredBeneficiary, registeredTag,
      inputsEq, valid, stateEq, registeredBeneficiaryOk, registeredTagOk,
      oracle, beneficiaryMatch, tagMatch⟩ := enabledState
    subst inputs before registeredBeneficiary registeredTag
    have accepted : authorize.run ctx (authorizeInputs beneficiary tag credential)
        (registryState beneficiary tag _root_.Bool.false) = .ok ([], registryState beneficiary tag _root_.Bool.true) := by
      exact (authorize_iff valid registeredBeneficiaryOk registeredTagOk []
        (registryState beneficiary tag _root_.Bool.true)).mpr
        ⟨oracle, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨[], registryState beneficiary tag _root_.Bool.true, accepted⟩
  · refine ⟨testContext, authorizeInputs 7 33 9, registryState 7 33 _root_.Bool.false,
      ?_, ?_, ?_⟩
    · exact ⟨7, 33, by decide, by decide, rfl⟩
    · refine ⟨rfl, 7, 33, 9, rfl, ?_⟩
      exact ⟨rfl, by decide, by decide, by decide⟩
    · refine ⟨7, 33, 9, 7, 33, rfl, ?_, rfl, by decide, by decide, rfl, rfl, rfl⟩
      exact ⟨rfl, by decide, by decide, by decide⟩

theorem successful_example :
    authorize.run testContext (authorizeInputs 7 33 9) (registryState 7 33 _root_.Bool.false) =
      .ok ([], registryState 7 33 _root_.Bool.true) := by
  with_unfolding_all rfl

theorem mismatched_registration_rejected :
    authorize.run testContext (authorizeInputs 7 33 9) (registryState 8 33 _root_.Bool.false) =
      .error "state transition guard failed" := by
  with_unfolding_all rfl

theorem mismatched_tag_rejected :
    authorize.run testContext (authorizeInputs 7 33 9) (registryState 7 34 _root_.Bool.false) =
      .error "state transition guard failed" := by
  with_unfolding_all rfl

theorem mismatched_credential_rejected :
    authorize.run testContext (authorizeInputs 7 33 8) (registryState 7 33 _root_.Bool.false) =
      .error "circuit constraint failed" := by
  with_unfolding_all rfl

theorem replay_rejected :
    authorize.run testContext (authorizeInputs 7 33 9) (registryState 7 33 _root_.Bool.true) =
      .error "state transition guard failed" := by
  with_unfolding_all rfl

#noctium_register_functional functional for policy
#print axioms functional
#print axioms authorize_iff
#print axioms successful_example

end Noctium.EligibilityRegistryVerification
