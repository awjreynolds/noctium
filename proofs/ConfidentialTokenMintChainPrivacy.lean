import proofs.ConfidentialTokenMintChainObserver

/-! Two-run policy for the reviewed mint pair's chain observer.
On commit the authorized projection includes the ordered raw states, even
when ciphertext or memo bytes differ. Supply and the recovered amount are
derived from those states. Refusal exposes only the decision. Authentication
and cryptographic assumptions follow ConfidentialTokenMintChainObserver. -/
namespace OpenZeppelinPort.ConfidentialTokenMintChainObserver

open Noctium Noctium.Verification AtomicPair
open ConfidentialTokenMintPairRelease (Attempt result preview)

/-- Compare the membership release for each reviewed request directly.
No inference from a commitment to its hidden inputs is needed. -/
theorem committed_two_run_iff {a b : Attempt} {x y : Snapshot LedgerState LedgerState}
    (left : result a = some x) (right : result b = some y) :
    observe a = observe b ↔
      preview a = preview b ∧
      (a.start.caller, x.caller) = (b.start.caller, y.caller) ∧
      (a.start.callee, x.callee) = (b.start.callee, y.callee) ∧
      ConfidentialTokenMintRelease.release a.start.callee a.req.recipient =
        ConfidentialTokenMintRelease.release b.start.callee b.req.recipient := by
  rw [committed left, committed right, ← membership_view left, ← membership_view right]
  constructor
  · intro same
    have views := Option.some.inj (congrArg Prod.snd same)
    exact ⟨congrArg SuccessView.claim views, congrArg SuccessView.callerStates views,
      congrArg SuccessView.tokenStates views, congrArg SuccessView.membership views⟩
  · rintro ⟨claim, caller, token, membership⟩
    have supply := congrArg (fun states : LedgerState × LedgerState =>
      ConfidentialTokenMintObserver.observe states.1 states.2) token
    change ConfidentialTokenMintObserver.observe a.start.callee x.callee =
      ConfidentialTokenMintObserver.observe b.start.callee y.callee at supply
    simp only [successView] at membership ⊢
    rw [claim, supply, membership, caller, token]

theorem refused_two_run {a b : Attempt} (left : result a = none) (right : result b = none) :
    observe a = observe b := by
  rw [(refused left).1, (refused right).1]

theorem commit_distinguishes_refusal {a b : Attempt} {next : Snapshot LedgerState LedgerState}
    (left : result a = some next) (right : result b = none) :
    observe a ≠ observe b := by
  rw [committed left, (refused right).1]
  intro same
  cases same

end OpenZeppelinPort.ConfidentialTokenMintChainObserver
