import proofs.ConfidentialTokenClaimObservation
import proofs.ConfidentialTokenMintComposition
import proofs.ConfidentialTokenMintChainPrivacy

/-! The caller claim comes from its replayed public groups. The mint
commitment and membership projection come from the modeled Rust public
fields. The host authenticates the two ordered offers, their identities,
the entering ledger states, the oracle response and the settlement decision.
The private operand comparison is a local admission check. The chain view
omits those operands, the proof, fees and timing. These results concern
selected fields and imply no hiding property of the hash or ciphertext. -/

namespace OpenZeppelinPort.ConfidentialTokenMintNativeObservers

open Noctium Noctium.Verification NativeRelation AtomicPair
open ConfidentialTokenMintCaller (Claim mintSelector callerEntry)
open ConfidentialTokenMintPairRelease (Attempt result preview)
open ConfidentialTokenMintComposition (compositionParentsTwo publicClaim)
open ConfidentialTokenMintRelease (Release release)
open ConfidentialTokenMintNativeRelease (NativeTrace releaseFromPublicFields)
open ConfidentialTokenClaimBinding (requestOf operands)
open ConfidentialTokenMintProcessorScalar (ScalarState)

/-- Decoded offer identities come from the review. The mint selector is
fixed by this specialization. The caller's own communication commitment
is an independent header, distinct from the claimed mint commitment. -/
structure Frame where
  caller : List Nat
  target : List Nat
  callerCommitment : Scalar
  pub : List Scalar
  groups : List (List Scalar)
  stored : Option Scalar
  hashInputs : List Nat
  opening : Nat
  args : List Scalar
  fields : List Scalar

def Frame.claim (f : Frame) : Option Claim :=
  ConfidentialTokenClaimObservation.observe f.pub f.groups

def Frame.linked (f : Frame) : _root_.Bool :=
  match f.claim, f.fields[1]? with
  | some c, some d =>
    decide (f.hashInputs = f.opening :: f.args.map Fin.val ∧ f.stored = some d ∧
      compositionParentsTwo
        ⟨f.caller, EntryPointHash.hash callerEntry.name, f.callerCommitment.val, [publicClaim c]⟩
        ⟨f.target, mintSelector, d.val, []⟩ = some [none, some 0])
  | _, _ => Bool.false

/-- This projection concerns the linked case, so the parent edge is fixed.
Membership decoding alone does not certify a mint execution. -/
def Frame.selected (f : Frame) : Option Claim × Option Scalar × Option Release :=
  (f.claim, f.fields[1]?, releaseFromPublicFields f.fields)

/-- Release the checked claim after the modeled settlement decision.
A refusal, including a failed parent link or operand check, carries no claim.
The host supplies the settlement decision for this same attempt. -/
def Frame.reviewedClaim (f : Frame) (committed : _root_.Bool) : _root_.Bool × Option Claim :=
  if f.linked && committed then (Bool.true, f.claim) else (Bool.false, none)

theorem reviewed_claim_refused (f : Frame) (committed : _root_.Bool)
    (refused : f.linked = Bool.false ∨ committed = Bool.false) :
    f.reviewedClaim committed = (Bool.false, none) := by
  rcases refused with link | decision
  · simp [Frame.reviewedClaim, link]
  · simp [Frame.reviewedClaim, decision]

theorem linked_iff (f : Frame) (d : Scalar) (stored : f.stored = some d) :
    f.linked = Bool.true ↔
      f.hashInputs = f.opening :: f.args.map Fin.val ∧
      f.fields[1]? = some d ∧ f.callerCommitment.val ≠ d.val ∧
      f.claim = some ⟨f.target, mintSelector, d.val⟩ ∧ f.caller ≠ f.target := by
  unfold Frame.linked
  cases claim : f.claim with
  | none => simp
  | some c =>
    cases field : f.fields[1]? with
    | none => simp
    | some actual =>
      simp only [decide_eq_true_eq, stored, Option.some.injEq,
        ConfidentialTokenMintComposition.compositionParentsTwo_linked_iff]
      by_cases same : d = actual
      · subst actual
        cases c
        simp [publicClaim]
      · simp [same, Ne.symm same]

/-- The source request is decoded from the caller's private tape. The
callee's address, commitment and membership release are not premises. -/
structure Trace (a : Attempt) where
  callee : NativeTrace
  state : callee.state = a.start.callee
  context : callee.ctx = a.ctx
  callerCommitment : Scalar
  artifact : ArtifactBytes.Bytes
  pub : List Scalar
  priv : List Scalar
  active : List Scalar
  out : ScalarState
  digest : Scalar
  parsed : requestOf priv = some a.req
  replayed : ConfidentialTokenClaimProcessor.replay artifact pub priv active
    (a.req.preimage.map scalar) digest = some out
  modulus : a.ctx.modulus = Field.modulus
  oracle : a.ctx.transientHash a.req.preimage = .ok digest.val
  destination : ConfidentialTokenMintNativeMeaning.ValidDigest a.review.token.address
  route : a.start.caller.cells.lookup "route" = some (.bytes 32 a.review.token.address)

variable {a b : Attempt}

def frame (t : Trace a) : Frame :=
  ⟨a.review.caller.address, a.review.token.address, t.callerCommitment, t.pub, t.out.groups,
    t.out.memory "%v120", operands t.out, a.intent.opening, t.callee.args, t.callee.rustFinal.pis⟩

/-- An equal public digest is insufficient. The private comparison recovers
the exact ordered recipient, value and opening from the two processor runs. -/
theorem private_iff (t : Trace a) :
    (frame t).hashInputs = (frame t).opening :: (frame t).args.map Fin.val ↔
      a.req.recipient = t.callee.address ∧
      a.req.value = (t.callee.w.native "%input_value").val ∧ a.req.opening = a.intent.opening := by
  have gates := t.callee.verified
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at gates
  change operands t.out = a.intent.opening :: t.callee.args.map Fin.val ↔ _
  rw [(ConfidentialTokenClaimBinding.operands_exact t.parsed t.replayed).1, t.callee.recipient]
  exact ConfidentialTokenMintPreviewClaim.checked_preimage_iff (req := a.req)
    gates.1.1.1 t.callee.decoded t.callee.sat
    (ConfidentialTokenClaimBinding.request_bounds t.parsed).2.1 a.intent.opening

theorem decoded_link_exact (t : Trace a) (ok : (frame t).linked = Bool.true) :
    (frame t).claim = preview a ∧
    preview a = some ⟨a.review.token.address, mintSelector, t.digest.val⟩ ∧
    t.callee.preimage.communicationCommitment = t.digest ∧
    t.callee.address = a.req.recipient ∧
    (t.callee.w.native "%input_value").val = a.req.value ∧ a.intent.opening = a.req.opening := by
  obtain ⟨_, recipient, amount, _, opening⟩ := ConfidentialTokenClaimBinding.request_bounds t.parsed
  have evaluated : preview a = some ⟨a.review.token.address, mintSelector, t.digest.val⟩ :=
    ConfidentialTokenMintPairRelease.preview_of_valid
      ⟨t.modulus, opening, recipient, amount, t.destination, t.oracle, t.digest.isLt⟩ t.route
  obtain ⟨inputs, field, _, claim, _⟩ := (linked_iff (frame t) t.digest
    (ConfidentialTokenClaimBinding.operands_exact t.parsed t.replayed).2).mp ok
  obtain ⟨addressEq, amountEq, openingEq⟩ := (private_iff t).mp inputs
  have verified := ConfidentialTokenMintComposition.checked_public_communication_commitment t.callee
  exact ⟨claim.trans evaluated.symm, evaluated, Option.some.inj (verified.symm.trans field),
    addressEq.symm, amountEq.symm, openingEq.symm⟩

/-- Recompute the checked header from the callee arguments under the
shared context. Agreement of the oracle on the caller request suffices. -/
theorem communication_exact (t : Trace a) (ok : (frame t).linked = Bool.true) :
    ConfidentialTokenMintPreview.communication t.callee.ctx a.intent.opening t.callee.args =
      some t.callee.preimage.communicationCommitment := by
  obtain ⟨_, _, header, _, _, nonce⟩ := decoded_link_exact t ok
  obtain ⟨_, _, _, nonzero, small⟩ := ConfidentialTokenClaimBinding.request_bounds t.parsed
  obtain ⟨inputs, _⟩ := (linked_iff (frame t) t.digest
    (ConfidentialTokenClaimBinding.operands_exact t.parsed t.replayed).2).mp ok
  have ordered : a.req.preimage = a.intent.opening :: t.callee.args.map Fin.val :=
    (ConfidentialTokenClaimBinding.operands_exact t.parsed t.replayed).1.symm.trans inputs
  have reduced : scalar t.digest.val = t.digest := Fin.ext (Nat.mod_eq_of_lt t.digest.isLt)
  rw [← nonce] at small nonzero
  simp [ConfidentialTokenMintPreview.communication, guard, header, Nat.pos_of_ne_zero nonzero,
    small, t.context, ← ordered, t.oracle, Except.toOption, t.digest.isLt, reduced]

theorem selected_exact (t : Trace a) (ok : (frame t).linked = Bool.true) :
    (frame t).selected = (preview a, (preview a).map (fun c => scalar c.commitment),
      some (release a.start.callee a.req.recipient)) := by
  obtain ⟨claim, evaluated, header, recipient, _, _⟩ := decoded_link_exact t ok
  have fields := ConfidentialTokenMintComposition.checked_public_communication_commitment t.callee
  have decoded := congrArg Prod.snd (ConfidentialTokenMintNativeRelease.accepted_observe_exact t.callee)
  change releaseFromPublicFields t.callee.rustFinal.pis =
    some (release t.callee.state t.callee.address) at decoded
  unfold Frame.selected
  rw [claim, evaluated]
  change (_, t.callee.rustFinal.pis[1]?, releaseFromPublicFields t.callee.rustFinal.pis) = _
  rw [fields, header, decoded, t.state, recipient]
  have reduced : scalar t.digest.val = t.digest := Fin.ext (Nat.mod_eq_of_lt t.digest.isLt)
  simp only [Option.map_some, reduced]

theorem selected_two_run_iff (left : Trace a) (right : Trace b)
    (l : (frame left).linked = Bool.true) (r : (frame right).linked = Bool.true) :
    (frame left).selected = (frame right).selected ↔
      preview a = preview b ∧ release a.start.callee a.req.recipient =
        release b.start.callee b.req.recipient := by
  rw [selected_exact left l, selected_exact right r]
  constructor
  · intro same
    exact ⟨congrArg Prod.fst same, Option.some.inj (congrArg (fun v => v.2.2) same)⟩
  · rintro ⟨claim, membership⟩
    rw [claim, membership]

/-- The state pairs here are the ordered authenticated states of this
settlement. Public supply and amount are determined by those states. -/
theorem committed_chain_iff (left : Trace a) (right : Trace b)
    (l : (frame left).linked = Bool.true) (r : (frame right).linked = Bool.true)
    {x y : Snapshot LedgerState LedgerState} (lc : result a = some x) (rc : result b = some y) :
    ConfidentialTokenMintChainObserver.observe a = ConfidentialTokenMintChainObserver.observe b ↔
      (frame left).selected = (frame right).selected ∧
      (a.start.caller, x.caller) = (b.start.caller, y.caller) ∧
      (a.start.callee, x.callee) = (b.start.callee, y.callee) := by
  rw [ConfidentialTokenMintChainObserver.committed_two_run_iff lc rc,
    selected_two_run_iff left right l r]
  exact ⟨fun h => ⟨⟨h.1, h.2.2.2⟩, h.2.1, h.2.2.1⟩,
    fun h => ⟨h.1.1, h.2.1, h.2.2, h.1.2⟩⟩

/-- Adding the checked link to source admission yields the same minimal
observation as gating the decoded caller claim on the modeled commit.
This equality covers a checked trace whose link failed and a valid link
whose source settlement refused. Both cases publish only the decision. -/
theorem reviewed_claim_exact (t : Trace a) :
    (frame t).reviewedClaim (result a).isSome =
      ConfidentialTokenMintPairRelease.observe
        {a with accepted := a.accepted && (frame t).linked} := by
  by_cases link : (frame t).linked = Bool.true
  · have gated : {a with accepted := a.accepted && (frame t).linked} = a := by
      simp [link]
    rw [gated, ConfidentialTokenMintPairRelease.observe,
      ConfidentialTokenMintPairRelease.commit_bit, Frame.reviewedClaim, link, Bool.true_and,
      (decoded_link_exact t link).1]
    cases (result a).isSome <;> rfl
  · have failed : (frame t).linked = Bool.false := by simpa using link
    have no : result {a with accepted := a.accepted && (frame t).linked} = none := by
      change commit (ConfidentialTokenMintPair.pair a.ctx a.intent a.req a.inputs) a.id
        ((a.accepted && (frame t).linked) && a.review.admits a.id a.intent) a.start = none
      rw [failed, Bool.and_false]
      rfl
    rw [reviewed_claim_refused _ _ (.inl failed), ConfidentialTokenMintPairRelease.refused no]

/-- At commit the checked claim contains the reviewed token address, the
fixed mint selector and the mint's checked public communication commitment. -/
theorem reviewed_claim_committed (t : Trace a) (linked : (frame t).linked = Bool.true)
    {next : Snapshot LedgerState LedgerState} (ok : result a = some next) :
    (frame t).reviewedClaim (result a).isSome =
      (Bool.true, some ⟨a.review.token.address, mintSelector,
        t.callee.preimage.communicationCommitment.val⟩) := by
  obtain ⟨claim, evaluated, header, _, _, _⟩ := decoded_link_exact t linked
  simp [Frame.reviewedClaim, linked, ok, claim, evaluated, header]

/-- A linked preview may precede a refusal. The committed event then
suppresses even a successfully decoded claim. No peer delivery is assumed. -/
theorem refused_after_preview (t : Trace a) (ok : (frame t).linked = Bool.true)
    (no : result a = none) :
    (frame t).claim = preview a ∧ (frame t).claim ≠ none ∧
    ConfidentialTokenMintPairRelease.observe a = (Bool.false, none) ∧
    ConfidentialTokenMintChainObserver.observe a = (Bool.false, none) := by
  obtain ⟨claim, evaluated, _⟩ := decoded_link_exact t ok
  refine ⟨claim, by rw [claim, evaluated]; simp, ?_, (ConfidentialTokenMintChainObserver.refused no).1⟩
  rw [ConfidentialTokenMintPairRelease.observe, ConfidentialTokenMintPairRelease.commit_bit, no]
  rfl

end OpenZeppelinPort.ConfidentialTokenMintNativeObservers
