import proofs.EligibilityRegistryIdentity
import proofs.EligibilityRegistryRelation
import proofs.EligibilityRegistryImpact

namespace Noctium.EligibilityRegistryOperation

open Verification NativeRelation EligibilityRegistryVerification
open EligibilityRegistryRelation (program streams)
open EligibilityRegistryIdentity (check_sound decode header)
open EligibilityRegistryImpact (referencePlan operations environment initial successor)

/-- Authenticate the exact source emission and both independent decoders.
Provenance of the build and the ledger snapshot is a host obligation. -/
def checked (plan call : ArtifactBytes.Bytes) : _root_.Bool :=
  EligibilityRegistryIdentity.check program referencePlan plan call

def represented (registered registeredTag : Scalar) (used : _root_.Bool) : LedgerState :=
  registryState registered.val registeredTag.val used

def inputs (credential beneficiary tag : Scalar) : EvalEnv :=
  authorizeInputs beneficiary.val tag.val credential.val

/-- Public and private streams remain separate from the ordered call header.
No assumption identifies a satisfying witness with a compiler evaluator. -/
def acceptsCall (call : ArtifactBytes.Bytes) (hash : Hash)
    (credential beneficiary tag registered registeredTag : Scalar) (used : _root_.Bool)
    (groups : List (List Scalar)) : Prop :=
  ∃ body w, decode call = .ok (header body) ∧
    CircuitSatisfies hash body (streams credential registered registeredTag used) w groups ∧
    w "%input_beneficiary" = beneficiary ∧ w "%input_tag" = tag

structure Execution (plan : ArtifactBytes.Bytes) (registered registeredTag : Scalar)
    (used : _root_.Bool) (groups : List (List Scalar)) : Prop where
  parsed : ArtifactBytes.parse plan = .ok (ArtifactBytes.tree plan)
  evaluated : ImpactPlanAgreement.evaluatePlan 2 EligibilityRegistryImpact.context
    (environment registered registeredTag used) (ArtifactBytes.tree plan) =
      some (operations registered registeredTag used)
  schedule : ImpactTranscriptSchedule.evaluateSchedule 2 EligibilityRegistryImpact.context
    (environment registered registeredTag used) (fun _ => none) (ArtifactBytes.tree plan) =
      some (List.replicate 12 none)
  transcript : groups = NativeState.groups (operations registered registeredTag used)
  executed : NativeState.run (operations registered registeredTag used)
    (initial registered registeredTag used) = some (successor registered registeredTag used)

variable {plan call : ArtifactBytes.Bytes} {ctx : EvalContext} {hash : Hash}
    {credential beneficiary tag registered registeredTag : Scalar} {used : _root_.Bool}
    {groups : List (List Scalar)}

private theorem source_iff (agreement : HashAgreement ctx hash) (outputs : EvalEnv)
    (after : LedgerState) :
    authorize.run ctx (inputs credential beneficiary tag) (represented registered registeredTag used) =
      .ok (outputs, after) ↔
    hash [scalar 17, credential, beneficiary] = tag ∧ registered = beneficiary ∧
    registeredTag = tag ∧ used = Bool.false ∧ outputs = [] ∧
    after = represented registered registeredTag Bool.true := by
  have bound (x : Scalar) : x.val < ctx.modulus := agreement.modulus.symm ▸ x.isLt
  have valid : Canonical ctx beneficiary.val tag.val credential.val :=
    ⟨agreement.modulus, bound _, bound _, bound _⟩
  have oracle : ctx.poseidon2 17 credential.val beneficiary.val =
      .ok (hash [scalar 17, credential, beneficiary]).val := agreement.calls (scalar 17) credential beneficiary
  unfold inputs represented
  rw [authorize_iff valid (bound registered) (bound registeredTag), oracle]
  simp only [Except.ok.injEq, Fin.val_inj]

/-- Exact equivalence on the selected ledger representation. The VM's
comparison reads the entering registration, and the only write sets used. -/
theorem preservation (cert : checked plan call = Bool.true)
    (agreement : HashAgreement ctx hash) :
    acceptsCall call hash credential beneficiary tag registered registeredTag used groups ↔
    authorize.run ctx (inputs credential beneficiary tag) (represented registered registeredTag used) =
      .ok ([], represented registered registeredTag Bool.true) ∧
    Execution plan registered registeredTag used groups := by
  have identity := check_sound cert
  have relation := EligibilityRegistryRelation.satisfies_iff hash credential beneficiary tag
    registered registeredTag used groups
  rw [source_iff agreement]
  constructor
  · rintro ⟨body, w, decoded, sat, b, t⟩
    have eq : body = program := congrArg NativeRelationJson.ScalarCall.body
      (Except.ok.inj (decoded.symm.trans identity.decoded))
    subst body
    obtain ⟨h, rb, rt, unspent, transcript⟩ := relation.mp ⟨w, sat, b, t⟩
    exact ⟨⟨h, rb, rt, unspent, rfl, rfl⟩, identity.parsed,
      EligibilityRegistryImpact.evaluate _ identity.matched _ _ _,
      EligibilityRegistryImpact.activity _ identity.matched _,
      transcript, EligibilityRegistryImpact.execution _ _ _⟩
  · rintro ⟨⟨h, rb, rt, unspent, _, _⟩, exec⟩
    obtain ⟨w, sat, b, t⟩ := relation.mpr ⟨h, rb, rt, unspent, exec.transcript⟩
    exact ⟨program, w, identity.decoded, sat, b, t⟩

/-- Start with independently supplied circuit reads and an actual VM
pre-state. The stack comparisons force agreement with the registration.
The spent bit rules out a second successful authorization. -/
theorem soundness (cert : checked plan call = Bool.true)
    (agreement : HashAgreement ctx hash)
    {seen seenTag : Scalar} {flag : _root_.Bool} {after : NativeState.Machine}
    (sat : acceptsCall call hash credential beneficiary tag seen seenTag flag groups)
    (ran : NativeState.run (operations seen seenTag flag)
      (initial registered registeredTag used) = some after) :
    used = Bool.false ∧ seen = registered ∧ seenTag = registeredTag ∧ flag = used ∧
    after = successor registered registeredTag used ∧
    authorize.run ctx (inputs credential beneficiary tag) (represented registered registeredTag used) =
      .ok ([], represented registered registeredTag Bool.true) ∧
    Execution plan registered registeredTag used groups := by
  obtain ⟨rfl, rfl, rfl, state⟩ := EligibilityRegistryImpact.reads_exact ran
  obtain ⟨source, exec⟩ := (preservation cert agreement).mp sat
  have unspent := ((source_iff agreement _ _).mp source).2.2.2.1
  exact ⟨unspent, rfl, rfl, rfl, state, source, exec⟩

theorem replay_rejected (cert : checked plan call = Bool.true)
    (agreement : HashAgreement ctx hash)
    {seen seenTag : Scalar} {flag : _root_.Bool}
    (sat : acceptsCall call hash credential beneficiary tag seen seenTag flag groups) :
    NativeState.run (operations seen seenTag flag) (initial registered registeredTag Bool.true) =
      none := by
  cases h : NativeState.run (operations seen seenTag flag) (initial registered registeredTag Bool.true) with
  | none => rfl
  | some after => exact False.elim (by have := (soundness cert agreement sat h).1; contradiction)

/-- Successful source execution constructs a native witness and the full
observed transcript. No VM execution premise is required. -/
theorem completeness (cert : checked plan call = Bool.true)
    (agreement : HashAgreement ctx hash) {outputs : EvalEnv} {after : LedgerState}
    (ran : authorize.run ctx (inputs credential beneficiary tag)
      (represented registered registeredTag used) = .ok (outputs, after)) :
    outputs = [] ∧ after = represented registered registeredTag Bool.true ∧
    ∃ observed, acceptsCall call hash credential beneficiary tag registered registeredTag used observed ∧
      Execution plan registered registeredTag used observed := by
  obtain ⟨h, rb, rt, unspent, empty, state⟩ := (source_iff agreement _ _).mp ran
  let observed := EligibilityRegistryRelation.groups registered registeredTag used
  obtain ⟨w, sat, b, t⟩ := (EligibilityRegistryRelation.satisfies_iff hash credential beneficiary
    tag registered registeredTag used observed).mpr ⟨h, rb, rt, unspent, rfl⟩
  have accepted : acceptsCall call hash credential beneficiary tag registered registeredTag used
      observed := ⟨program, w, (check_sound cert).decoded, sat, b, t⟩
  exact ⟨empty, state, observed, accepted, ((preservation cert agreement).mp accepted).2⟩

end Noctium.EligibilityRegistryOperation
