import proofs.PrivateClaimNativePrivacy
import proofs.ConfidentialTokenMintNativeRelease
import proofs.ConfidentialTokenMintChainObserver
import proofs.ConfidentialTokenMintPairRollback
import proofs.GuardedWitnessJournal
import proofs.SDKJournal
import proofs.SDKRecovery

/-! Recipient-indexed projections for the reviewed operations. These functions
specify permitted observations. They do not implement a network access check.
In particular public ledger data stays visible to every peer. -/
namespace Noctium.ObserverPolicy

open OpenZeppelinPort
open ConfidentialTokenMintCaller (Claim)
open Verification.NativeRelation (Scalar)

open ConfidentialTokenMintCaller in
def undeclaredCall : Entrypoint :=
  let raw := match commitment with
    | .disclose _ body => body
    | other => other
  {callerEntry with effects := [routeRead,
    .claimContractCall (.ref "target") (.bytes32Literal mintSelector) raw, incrementCount]}

/-- Remove just the source disclosure around the reviewed commitment. -/
theorem undeclared_call_rejected :
    Disclosure.entrypoint ConfidentialTokenMintCaller.callerEntry = .ok () ∧
    (Disclosure.entrypoint undeclaredCall).isOk = _root_.Bool.false := by
  exact ⟨ConfidentialTokenMintPairRelease.source_scope.2.2, by with_unfolding_all rfl⟩

inductive Audience where
  | chain
  | peer (address : List Nat)
  | provider
  | journal
  | caller
  deriving DecidableEq

/-- The receipt decision is public, including refusal. A separate peer
preview is scoped to the reviewed destination, even on a refused pair.
It is never substituted for the committed event. -/
def event (a : ConfidentialTokenMintPairRelease.Attempt) (who : Audience) :
    Option (_root_.Bool × Option Claim) :=
  if who = .chain then some (ConfidentialTokenMintPairRelease.observe a) else none

def preview (a : ConfidentialTokenMintPairRelease.Attempt) (who : Audience) : Option Claim :=
  if who = .peer a.review.token.address then ConfidentialTokenMintPairRelease.preview a else none

theorem wrong_peer (a : ConfidentialTokenMintPairRelease.Attempt) (other : List Nat)
    (wrong : other ≠ a.review.token.address) : preview a (.peer other) = none := by
  simp [preview, wrong]

theorem no_public_preview (a : ConfidentialTokenMintPairRelease.Attempt) :
    preview a .chain = none := by simp [preview]

theorem event_exact (a : ConfidentialTokenMintPairRelease.Attempt) :
    event a .chain = some (ConfidentialTokenMintPairRelease.allowed a) := by
  simp [event, ConfidentialTokenMintPairRelease.release_exact]

theorem event_two_run (a b : ConfidentialTokenMintPairRelease.Attempt) (who : Audience)
    (same : ConfidentialTokenMintPairRelease.allowed a = ConfidentialTokenMintPairRelease.allowed b) :
    event a who = event b who := by
  simp only [event, ConfidentialTokenMintPairRelease.release_exact, same]

/-- An observer given a peer's preview instead of the guarded event would
distinguish two rejections, including an off-route target. -/
theorem premature_preview_leaks :
    ∃ a b, event a .chain = event b .chain ∧
      ConfidentialTokenMintPairRelease.preview a ≠ ConfidentialTokenMintPairRelease.preview b := by
  obtain ⟨same, different, _⟩ := ConfidentialTokenMintPairRelease.changed_guard
  exact ⟨_, _, congrArg some same, different⟩

/-- Public membership is derived from the accepted native fields. The
address is bound to the witness by NativeTrace.recipient. -/
def membership (t : ConfidentialTokenMintNativeRelease.NativeTrace) (who : Audience) :=
  if who = .chain then some (ConfidentialTokenMintNativeRelease.observeAccepted t) else none

theorem membership_exact (t : ConfidentialTokenMintNativeRelease.NativeTrace) :
    membership t .chain =
      some (_root_.Bool.true, some (ConfidentialTokenMintRelease.release t.state t.address)) := by
  simp [membership, ConfidentialTokenMintNativeRelease.accepted_observe_exact]

theorem changed_recipient_rejected (t : ConfidentialTokenMintNativeRelease.NativeTrace)
    (other : List Nat) (wrong : other ≠ t.address) :
    membership t .chain ≠ some (_root_.Bool.true, some (ConfidentialTokenMintRelease.release t.state other)) := by
  rw [membership_exact]
  exact fun h => wrong (congrArg ConfidentialTokenMintRelease.Release.address
    (Option.some.inj (congrArg Prod.snd (Option.some.inj h)))).symm

/- A provider sees callback names and completion. Only the journal view
includes staged values. These projections exclude provider arguments. -/
open GuardedWitnessDisclosure in
def callbackView (control : Lean.Json) (a : Attempt) (who : Audience) :=
  if who = .provider then observe callbacks control a else none

open GuardedWitnessDisclosure in
def writeView (control : Lean.Json) (a : Attempt) (who : Audience) :=
  if who = .journal then observe staged control a else none

theorem private_write_scope (control : Lean.Json) (a : GuardedWitnessDisclosure.Attempt)
    (who : Audience) (other : who ≠ .journal) : writeView control a who = none := by
  simp [writeView, other]

open GuardedWitnessDisclosure in
theorem callback_policy (control : Lean.Json) (ok : GuardedWitnessControl.checked control = _root_.Bool.true)
    (a b : Attempt) :
    callbackView control a .provider = callbackView control b .provider ↔
      a.choice = b.choice ∧ phase a = phase b := by
  simpa [callbackView] using callbacks_iff control ok a b

open GuardedWitnessDisclosure in
theorem write_policy (control : Lean.Json) (ok : GuardedWitnessControl.checked control = _root_.Bool.true)
    (a b : Attempt) :
    writeView control a .journal = writeView control b .journal ↔
      a.choice = b.choice ∧ phase a = phase b ∧
      (phase a = .amountRejected ∨ a.expected = b.expected) := by
  simpa [writeView] using staged_iff control ok a b

/- The caller sees a value only on completion. A caller who receives no
value learns one refusal bit, without the provider's rejection phase. -/
open GuardedWitnessDisclosure in
def returned (control : Lean.Json) (a : Attempt) (who : Audience) : Option Scalar :=
  if who = .caller then
    (GuardedWitnessControl.run control a.choice a.expected a.amount a.tail).bind
      fun result => result.2.map Prod.fst
  else none

open GuardedWitnessDisclosure in
theorem returned_exact (control : Lean.Json) (ok : GuardedWitnessControl.checked control = _root_.Bool.true)
    (a : Attempt) : returned control a .caller =
      if phase a = .completed then some a.expected else none := by
  unfold returned
  rw [GuardedWitnessControl.schedule control ok]
  by_cases h : a.amount = a.expected <;> by_cases k : a.tail = a.expected <;>
    simp [phase, h, k]

open GuardedWitnessDisclosure in
theorem caller_two_run (control : Lean.Json) (ok : GuardedWitnessControl.checked control = _root_.Bool.true)
    (a b : Attempt) (decision : phase a = .completed ↔ phase b = .completed)
    (values : phase a = .completed → a.expected = b.expected) :
    returned control a .caller = returned control b .caller := by
  rw [returned_exact control ok, returned_exact control ok]
  by_cases h : phase a = .completed
  · simp [h, decision.mp h, values h]
  · simp [h, mt decision.mpr h]

/- Replacing the caller's observation by the provider's callback transcript
would expose the chosen branch even for equal successful returns. -/
open GuardedWitnessDisclosure in
theorem provider_is_distinct (control : Lean.Json)
    (ok : GuardedWitnessControl.checked control = _root_.Bool.true) (x : Scalar) :
    let a : Attempt := ⟨_root_.Bool.true, x, x, x⟩
    let b : Attempt := ⟨_root_.Bool.false, x, x, x⟩
    returned control a .caller = returned control b .caller ∧
      callbackView control a .provider ≠ callbackView control b .provider := by
  dsimp only
  rw [returned_exact control ok, returned_exact control ok, ne_eq, callback_policy control ok]
  simp [phase]

end Noctium.ObserverPolicy
