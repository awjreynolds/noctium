import proofs.EligibilityEscrowArtifact
import proofs.EligibilityEscrowPair
import proofs.EligibilityEscrowVerification

namespace Noctium.EligibilityEscrowPayoutBridge

open Verification NativeRelation
open EligibilityEscrowAuthenticated
open EligibilityEscrowPair
open EligibilityEscrowCompositionProof (attempt observedCredit)

def standaloneBefore (state : State) : LedgerState :=
  EligibilityEscrowProof.escrow state.registeredTag.val state.locked.val 0 0

def standaloneAfter (state : State) (request : Request) : LedgerState :=
  EligibilityEscrowProof.escrow state.registeredTag.val 0 state.locked.val request.beneficiary.val

def standaloneCall (ctx : EvalContext) (state : State) (request : Request) :
    Except String (EvalEnv × LedgerState) :=
  EligibilityEscrowProof.release.run ctx
    (EligibilityEscrowProof.inputs request.beneficiary.val request.tag.val request.credential.val)
    (standaloneBefore state)

def payoutCells (state : LedgerState) : Option Nat × Option Nat × Option Nat :=
  (observedLocked state, observedCredit state, observedPayee state)

/-- The projection retains the three cells shared by both source payouts.
The standalone registration tag and the vault registry address stay in
their respective source states. -/
theorem payout_projection (state : State) (request : Request) :
    payoutCells (state.after request).2 = payoutCells (standaloneAfter state request) := by
  rfl

private theorem standalone_success_iff {ctx : EvalContext} {hash : Hash} (hashes : HashAgreement ctx hash)
    (state : State) (request : Request) (positive : 0 < state.locked.val)
    (bound : state.locked.val < 2 ^ 64) :
    standaloneCall ctx state request = .ok ([], standaloneAfter state request) ↔
      hash [scalar 17, request.credential, request.beneficiary] = request.tag ∧
      state.registeredTag = request.tag := by
  have canonical : EligibilityEscrowProof.Canonical ctx request.beneficiary.val request.tag.val
      request.credential.val :=
    ⟨hashes.modulus, by simpa only [hashes.modulus] using request.beneficiary.isLt,
      by simpa only [hashes.modulus] using request.tag.isLt,
      by simpa only [hashes.modulus] using request.credential.isLt⟩
  have tagBound : state.registeredTag.val < ctx.modulus := by
    simpa only [hashes.modulus] using state.registeredTag.isLt
  have funds : state.locked.val ≤ EligibilityEscrowProof.maxAmount := by
    unfold EligibilityEscrowProof.maxAmount
    omega
  have digest := hashes.calls (scalar 17) request.credential request.beneficiary
  change ctx.poseidon2 17 request.credential.val request.beneficiary.val =
    .ok (hash [scalar 17, request.credential, request.beneficiary]).val at digest
  unfold standaloneCall standaloneBefore standaloneAfter
  rw [EligibilityEscrowProof.release_iff canonical tagBound funds (Nat.zero_le _) 0,
    digest]
  constructor
  · rintro ⟨eligibility, tag, _, _, _, _⟩
    exact ⟨Fin.ext (Except.ok.inj eligibility), Fin.ext tag⟩
  · rintro ⟨eligibility, tag⟩
    exact ⟨congrArg (Except.ok ∘ Fin.val) eligibility, congrArg Fin.val tag,
      Nat.ne_of_gt positive, rfl, rfl, rfl⟩

/-- The funded compositional commit adds beneficiary binding, registry
freshness, and child linkage to the standalone source payout condition.
The compared programs, source layouts and verification slots are distinct. -/
theorem pair_commits_iff_standalone_and_linked {ctx : EvalContext} {hash : Hash}
    (artifacts : Artifacts) (state : State) (request : Request) (agreement : Agreement ctx hash request)
    (positive : 0 < state.locked.val) (bound : state.locked.val < 2 ^ 64) (child : Child) :
    attempt (submit ctx request child) state.before = (Bool.true, state.after request) ↔
      standaloneCall ctx state request = .ok ([], standaloneAfter state request) ∧
      state.registered = request.beneficiary ∧ state.used = Bool.false ∧
      child = linkedChild state request hash := by
  rw [funded_iff artifacts agreement state positive bound child]
  rw [standalone_success_iff agreement.registryHash state request positive bound]
  constructor
  · intro committed
    split at committed
    · rename_i matched
      obtain ⟨eligible, registered, tag, unused, _, _⟩ :=
        (verified_iff artifacts hash request state).mp matched.1
      exact ⟨⟨eligible, tag⟩, registered, unused, matched.2⟩
    · exact (Bool.false_ne_true (congrArg Prod.fst committed)).elim
  · rintro ⟨⟨eligible, tag⟩, registered, unused, linked⟩
    have verified := (verified_iff artifacts hash request state).mpr
      ⟨eligible, registered, tag, unused, positive, bound⟩
    rw [ite_eq_left ⟨verified, linked⟩]

/-- Apply the reviewed standalone policy to the projected source call.
Its postcondition includes the full payout, conservation and replay refusal. -/
theorem composed_commit_obeys_standalone_policy {ctx : EvalContext} {hash : Hash}
    (artifacts : Artifacts) (state : State) (request : Request) (agreement : Agreement ctx hash request)
    (positive : 0 < state.locked.val) (bound : state.locked.val < 2 ^ 64) (child : Child)
    (committed : attempt (submit ctx request child) state.before = (Bool.true, state.after request)) :
    EligibilityEscrowVerification.postcondition ctx
      (EligibilityEscrowProof.inputs request.beneficiary.val request.tag.val request.credential.val)
      (standaloneBefore state) [] (standaloneAfter state request) ∧
    EligibilityEscrowVerification.invariant (standaloneAfter state request) := by
  have isolated := ((pair_commits_iff_standalone_and_linked artifacts state request agreement
    positive bound child).mp committed).1
  have funds : state.locked.val ≤ EligibilityEscrowProof.maxAmount := by
    unfold EligibilityEscrowProof.maxAmount
    omega
  have modulus := agreement.registryHash.modulus
  have canonical (value : Scalar) : value.val < ctx.modulus := by
    simpa only [modulus] using value.isLt
  apply EligibilityEscrowVerification.functional.preservation ctx _ _ [] _
  · exact ⟨state.registeredTag.val, state.locked.val, 0, 0, state.registeredTag.isLt,
      by decide, by simpa using funds, Or.inr rfl, rfl⟩
  · exact ⟨request.beneficiary.val, request.tag.val, request.credential.val, rfl,
      ⟨modulus, canonical _, canonical _, canonical _⟩⟩
  · exact isolated

/-- A compositional commit supplies a witness for separately checked standalone
artifacts and the same three source payout cells. It supplies no deployed
identity, verifier key, or proof interchange between these contracts. -/
theorem composed_commit_has_standalone_execution {ctx : EvalContext} {hash : Hash}
    (artifacts : Artifacts) (state : State) (request : Request) (agreement : Agreement ctx hash request)
    (positive : 0 < state.locked.val) (bound : state.locked.val < 2 ^ 64) (child : Child)
    (committed : attempt (submit ctx request child) state.before = (Bool.true, state.after request))
    (planBytes callBytes : ArtifactBytes.Bytes)
    (planMatches : EligibilityEscrowArtifact.Impact.matchesPlan planBytes = Bool.true)
    (callMatches : EligibilityEscrowArtifact.checkCircuit callBytes = Bool.true) :
    ∃ p w,
      EligibilityEscrowArtifact.decodeCircuit callBytes = .ok p ∧
      CircuitSatisfies hash p
        (EligibilityEscrowArtifact.streams request.beneficiary request.tag request.credential
          state.registeredTag state.locked zero) w
        (NativeState.groups (EligibilityEscrowArtifact.operations request.beneficiary request.tag
          state.registeredTag state.locked zero)) ∧
      ImpactPlanAgreement.runPlanBytes 2 EligibilityEscrowArtifact.Impact.context
        (EligibilityEscrowArtifact.Impact.environment request.beneficiary request.tag
          state.registeredTag state.locked zero) planBytes
        (EligibilityEscrowArtifact.entering state.registeredTag state.locked zero zero) =
          some (EligibilityEscrowArtifact.paid request.beneficiary request.tag state.registeredTag state.locked zero) ∧
      payoutCells (state.after request).2 = payoutCells (standaloneAfter state request) := by
  have isolated := ((pair_commits_iff_standalone_and_linked artifacts state request agreement
    positive bound child).mp committed).1
  obtain ⟨p, w, decoded, sat, ran, _, _⟩ := EligibilityEscrowArtifact.source_executes_artifacts
    planBytes callBytes hash ctx agreement.registryHash request.beneficiary request.tag request.credential
    state.registeredTag state.locked zero zero [] (standaloneAfter state request)
    bound (by decide) planMatches callMatches isolated
  exact ⟨p, w, decoded, sat, ran, payout_projection state request⟩

/-- Matching standalone credentials give no authority to send a different
child. A different supplied child leaves both composed ledgers unchanged. -/
theorem mismatched_child_blocks_pair {ctx : EvalContext} {hash : Hash}
    (artifacts : Artifacts) (state : State) (request : Request) (agreement : Agreement ctx hash request)
    (positive : 0 < state.locked.val) (bound : state.locked.val < 2 ^ 64) (child : Child)
    (mismatch : child ≠ linkedChild state request hash) :
    attempt (submit ctx request child) state.before = (Bool.false, state.before) := by
  rw [funded_iff artifacts agreement state positive bound child, ite_eq_right (fun succeeds => mismatch succeeds.2)]

end Noctium.EligibilityEscrowPayoutBridge
