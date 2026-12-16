import proofs.EscrowVaultAddress
import proofs.EligibilityRegistryOperation

namespace Noctium.EligibilityEscrowPair

open Verification NativeRelation NativeState EligibilityEscrowAuthenticated
open EligibilityEscrowCompositionProof (vault registry evaluateClaim attempt)
open EscrowVaultAddress (Address high low observedClaim)

structure Artifacts where
  registryPlan : ArtifactBytes.Bytes
  registryCall : ArtifactBytes.Bytes
  vaultPlan : ArtifactBytes.Bytes
  vaultCall : ArtifactBytes.Bytes
  registryChecked : EligibilityRegistryOperation.checked registryPlan registryCall = Bool.true
  vaultChecked : EscrowVaultIdentity.check EscrowVaultSchedule.referencePlan vaultPlan vaultCall = Bool.true

structure Request where
  opening : Scalar
  beneficiary : Scalar
  tag : Scalar
  credential : Scalar
  deriving DecidableEq

structure State where
  address : Address
  registered : Scalar
  registeredTag : Scalar
  used : _root_.Bool
  locked : Scalar
  frame : Slot

def State.before (s : State) : LedgerState × LedgerState :=
  (registryStateFor s.registered.val s.registeredTag.val s.used,
   vaultStateFor s.address.bytes s.locked.val)

def State.after (s : State) (q : Request) : LedgerState × LedgerState :=
  (registryStateFor s.registered.val s.registeredTag.val Bool.true,
   vaultStateAfterFor s.address.bytes s.locked.val q.beneficiary.val)

structure Agreement (ctx : EvalContext) (h : Hash) (q : Request) : Prop where
  registryHash : HashAgreement ctx h
  legacy : ctx.pagedBindings = []
  v2 : ctx.pagedBindingsV2 = []
  transient : ctx.transientHash [q.opening.val, q.beneficiary.val, q.tag.val] =
    .ok (h [q.opening, q.beneficiary, q.tag]).val

/-- Read observations and both claimed successors are supplied independently. -/
structure Evidence where
  seen : Scalar
  seenTag : Scalar
  flag : _root_.Bool
  groups : List (List Scalar)
  registryAfter : Machine
  selector : Scalar
  digest : Scalar
  funded : Scalar
  previous : Scalar
  recipient : Scalar
  vaultAfter : Machine

structure Verified (a : Artifacts) (h : Hash) (q : Request) (s : State) (e : Evidence) : Prop where
  authorize : EligibilityRegistryOperation.acceptsCall a.registryCall h q.credential
    q.beneficiary q.tag e.seen e.seenTag e.flag e.groups
  runRegistry : run (EligibilityRegistryImpact.operations e.seen e.seenTag e.flag)
    (EligibilityRegistryImpact.initial s.registered s.registeredTag s.used) = some e.registryAfter
  release : EscrowVaultOperation.Accepted a.vaultPlan h q.opening q.beneficiary q.tag s.frame
    (high s.address) (low s.address) s.locked zero zero e.selector e.digest e.funded
    e.previous e.recipient e.vaultAfter

variable {a : Artifacts} {ctx : EvalContext} {h : Hash} {q : Request} {s : State} {e : Evidence}

private theorem inputCircuit (modulus : ctx.modulus = Field.modulus) (q : Request) :
    vault.circuit.run ctx (vaultInputsFor q.opening.val q.beneficiary.val q.tag.val) = .ok [] := by
  have valid : vault.circuit.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [modulus]
    with_unfolding_all rfl
  unfold Circuit.run
  rw [valid]
  simp [EligibilityEscrowCompositionProof.vault, EscrowVault, escrowClaimInputs, vaultInputsFor,
    modulus, uniqueNames, runConstraints, Value.as, Value.pack, canonical_eq, List.lookup_cons,
    List.lookup_nil, Except.map, Functor.map,
    show ["opening", "beneficiary", "tag"].eraseDups.length = 3 by decide]

theorem native_successors (agreement : Agreement ctx h q) (verified : Verified a h q s e) :
    s.used = Bool.false ∧
    e.registryAfter = EligibilityRegistryImpact.successor s.registered s.registeredTag s.used ∧
    e.vaultAfter = EscrowVaultPayout.successor s.frame s.locked zero q.beneficiary ∧
    e.funded = s.locked ∧ e.previous = zero ∧ e.recipient = q.beneficiary ∧
    EligibilityRegistryOperation.Execution a.registryPlan s.registered s.registeredTag s.used e.groups := by
  obtain ⟨unused, _, _, _, post, _, exec⟩ := EligibilityRegistryOperation.soundness
    a.registryChecked agreement.registryHash verified.authorize verified.runRegistry
  obtain ⟨_, _, _, amount, empty, paid, released⟩ :=
    (EscrowVaultOperation.preservation a.vaultChecked h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp verified.release
  exact ⟨unused, post, released, amount, empty, paid, exec⟩

def expectedChild (s : State) (q : Request) (e : Evidence) : Child :=
  childFromCall s.address.bytes q.beneficiary.val q.tag.val e.digest.val

def submit (ctx : EvalContext) (q : Request) (child : Child) :=
  composedWith ctx q.opening.val q.beneficiary.val q.tag.val q.credential.val child

private theorem uniqueChild {opening beneficiary tag : Nat}
    {claim : EligibilityEscrowCompositionProof.Claim} {x y : Child}
    (hx : admitted ctx opening beneficiary tag claim x = Bool.true)
    (hy : admitted ctx opening beneficiary tag claim y = Bool.true) : x = y := by
  obtain ⟨tx, sx, cx, bx, ax⟩ := admitted_fields _ _ _ _ _ _ hx
  obtain ⟨ty, sy, cy, by', ay⟩ := admitted_fields _ _ _ _ _ _ hy
  cases x
  cases y
  simp only [Child.mk.injEq]
  exact ⟨tx.symm.trans ty, sx.symm.trans sy, cx.symm.trans cy, bx.trans by'.symm, ax.trans ay.symm⟩

/-- Both native observations refer to the same request. The independently
supplied child must match every source field before either state is committed. -/
theorem atomic_pair (agreement : Agreement ctx h q) (verified : Verified a h q s e)
    (child : Child) :
    attempt (submit ctx q child) s.before =
      if child = expectedChild s q e then (Bool.true, s.after q) else (Bool.false, s.before) := by
  obtain ⟨_, _, _, _, _, ran, _⟩ := EligibilityRegistryOperation.soundness
    a.registryChecked agreement.registryHash verified.authorize verified.runRegistry
  have auth : registry.run ctx (registryInputsFor q.beneficiary.val q.tag.val q.credential.val)
      (registryStateFor s.registered.val s.registeredTag.val s.used) =
      .ok ([], registryStateFor s.registered.val s.registeredTag.val Bool.true) := ran
  have modEq := agreement.registryHash.modulus
  obtain ⟨route, claim, admittedExpected⟩ := EscrowVaultAddress.claim_preserved a.vaultChecked ctx h
    s.address q.opening q.beneficiary q.tag s.frame s.locked zero zero e.selector e.digest
    e.funded e.previous e.recipient e.vaultAfter modEq agreement.legacy agreement.v2
    agreement.transient verified.release
  have valid := ((EscrowVaultOperation.preservation a.vaultChecked h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    verified.release).1
  obtain ⟨env, payout⟩ := vault_release_ctx ctx modEq agreement.legacy agreement.v2
    s.address.bytes s.locked.val q.opening.val q.beneficiary.val q.tag.val
    valid.positive (Nat.le_sub_one_of_lt valid.fundedWidth) q.beneficiary.isLt
  simp only [attempt, submit, State.before, composedWith, auth, inputCircuit modEq q, route, claim]
  by_cases same : child = expectedChild s q e
  · subst child
    simp only [expectedChild, admittedExpected, ite_true, payout]
    rfl
  · have denied : admitted ctx q.opening.val q.beneficiary.val q.tag.val
        (observedClaim s.address e.selector e.digest) child ≠ Bool.true :=
      fun ok => same (uniqueChild ok admittedExpected)
    simp only [denied, same, Bool.false_eq_true, ite_false]

def Eligible (h : Hash) (q : Request) (s : State) : Prop :=
  h [scalar 17, q.credential, q.beneficiary] = q.tag ∧
  s.registered = q.beneficiary ∧ s.registeredTag = q.tag ∧ s.used = Bool.false ∧
  0 < s.locked.val ∧ s.locked.val < 2^64

/-- Neither native witness is assumed. Existence is exactly the credential,
registration, freshness and funding policy for the represented initial state. -/
theorem verified_iff (a : Artifacts) (h : Hash) (q : Request) (s : State) :
    (∃ evidence, Verified a h q s evidence) ↔ Eligible h q s := by
  have decoded := (EligibilityRegistryIdentity.check_sound a.registryChecked).decoded
  constructor
  · rintro ⟨evidence, verified⟩
    obtain ⟨r1, r2, r3, _⟩ := EligibilityRegistryImpact.reads_exact verified.runRegistry
    obtain ⟨body, w, identity, sat, ben, tag⟩ := verified.authorize
    have eq : body = EligibilityRegistryRelation.program :=
      congrArg NativeRelationJson.ScalarCall.body (Except.ok.inj (identity.symm.trans decoded))
    subst body
    rw [r1, r2, r3] at sat
    obtain ⟨eligible, registered, matchesTag, fresh, _⟩ :=
      (EligibilityRegistryRelation.satisfies_iff h _ _ _ _ _ _ _).mp ⟨w, sat, ben, tag⟩
    have valid := ((EscrowVaultOperation.preservation a.vaultChecked h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
      verified.release).1
    exact ⟨eligible, registered, matchesTag, fresh, valid.positive, valid.fundedWidth⟩
  · rintro ⟨eligible, registered, matchesTag, fresh, positive, bound⟩
    let groups := EligibilityRegistryRelation.groups s.registered s.registeredTag s.used
    obtain ⟨w, sat, ben, tag⟩ := (EligibilityRegistryRelation.satisfies_iff h q.credential
      q.beneficiary q.tag s.registered s.registeredTag s.used groups).mpr
      ⟨eligible, registered, matchesTag, fresh, rfl⟩
    let evidence : Evidence := ⟨s.registered, s.registeredTag, s.used, groups,
      EligibilityRegistryImpact.successor s.registered s.registeredTag s.used,
      EscrowVaultSelector.low, h [q.opening, q.beneficiary, q.tag], s.locked, zero, q.beneficiary,
      EscrowVaultPayout.successor s.frame s.locked zero q.beneficiary⟩
    refine ⟨evidence, ⟨_, w, decoded, sat, ben, tag⟩,
      EligibilityRegistryImpact.execution _ _ _, ?_⟩
    apply (EscrowVaultOperation.preservation a.vaultChecked h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    have widths := EscrowVaultAddress.encoding s.address
    exact ⟨⟨widths.1, widths.2.1, bound, by decide, positive, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

def linkedChild (s : State) (q : Request) (h : Hash) :=
  childFromCall s.address.bytes q.beneficiary.val q.tag.val
    (h [q.opening, q.beneficiary, q.tag]).val

open scoped Classical in
/-- For a funded vault, the source commits exactly when both checked
operations have witnesses and the supplied child is the requested call. -/
theorem funded_iff (a : Artifacts) (agreement : Agreement ctx h q) (s : State)
    (positive : 0 < s.locked.val) (bound : s.locked.val < 2^64) (child : Child) :
    attempt (submit ctx q child) s.before =
      if (∃ evidence, Verified a h q s evidence) ∧ child = linkedChild s q h
        then (Bool.true, s.after q) else (Bool.false, s.before) := by
  classical
  by_cases witnesses : ∃ evidence, Verified a h q s evidence
  · obtain ⟨proof, ok⟩ := witnesses
    have digest := ((EscrowVaultOperation.preservation a.vaultChecked h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
      ok.release).2.2.1
    rw [atomic_pair agreement ok]
    have existsProof : ∃ evidence, Verified a h q s evidence := ⟨proof, ok⟩
    simp only [existsProof, true_and, expectedChild, linkedChild, digest]
  · rw [ite_eq_right (fun yes => witnesses yes.1)]
    have modulus := agreement.registryHash.modulus
    have small (x : Scalar) : x.val < ctx.modulus := modulus.symm ▸ x.isLt
    have canonical : EligibilityRegistryVerification.Canonical ctx q.beneficiary.val q.tag.val
        q.credential.val := ⟨modulus, small _, small _, small _⟩
    unfold attempt submit State.before composedWith
    cases run : registry.run ctx (registryInputsFor q.beneficiary.val q.tag.val q.credential.val)
        (registryStateFor s.registered.val s.registeredTag.val s.used) with
    | error _ => rfl
    | ok result =>
      obtain ⟨outputs, after⟩ := result
      obtain ⟨eligible, ben, tag, unused, _⟩ :=
        (EligibilityRegistryVerification.authorize_iff (used := s.used)
          canonical (small s.registered) (small s.registeredTag) outputs after).mp run
      have hashEq : ctx.poseidon2 17 q.credential.val q.beneficiary.val =
          .ok (h [scalar 17, q.credential, q.beneficiary]).val :=
        agreement.registryHash.calls (scalar 17) q.credential q.beneficiary
      exact False.elim (witnesses ((verified_iff a h q s).mpr
        ⟨Fin.ext (Except.ok.inj (hashEq.symm.trans eligible)), Fin.ext ben, Fin.ext tag,
          unused, positive, bound⟩))

end Noctium.EligibilityEscrowPair
