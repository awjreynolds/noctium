import proofs.EligibilityEscrowArtifact
import proofs.EligibilityEscrowVerification

namespace Noctium.EligibilityEscrowArtifact

open Verification NativeRelation
open EligibilityEscrowProof (inputs escrow release maxAmount)
open EligibilityEscrowVerification (invariant precondition enabled functional)

/-- The author policy's progress proof supplies a source release. Its admitted
arguments and invariant state supply canonical encodings for both artifacts. -/
theorem admitted_executes_artifacts (planBytes callBytes : ArtifactBytes.Bytes)
    (hash : Hash) (ctx : EvalContext) (hashes : HashAgreement ctx hash)
    (arguments : EvalEnv) (before : LedgerState)
    (stateOk : invariant before) (admitted : precondition ctx arguments before)
    (ready : enabled ctx arguments before)
    (planMatches : Impact.matchesPlan planBytes = Bool.true)
    (callMatches : checkCircuit callBytes = Bool.true) :
    ∃ (beneficiary tag credential locked oldPayee : Scalar) (p : Program) (w : Assignment),
      arguments = inputs beneficiary.val tag.val credential.val ∧
      before = escrow tag.val locked.val 0 oldPayee.val ∧
      decodeCircuit callBytes = .ok p ∧
      CircuitSatisfies hash p (streams beneficiary tag credential tag locked zero) w
        (NativeState.groups (operations beneficiary tag tag locked zero)) ∧
      ImpactPlanAgreement.runPlanBytes 2 Impact.context
        (Impact.environment beneficiary tag tag locked zero) planBytes
        (entering tag locked zero oldPayee) = some (paid beneficiary tag tag locked zero) ∧
      release.run ctx arguments before = .ok ([], escrow tag.val 0 locked.val beneficiary.val) := by
  obtain ⟨outputs, after, sourceOk⟩ := functional.progress ctx arguments before stateOk admitted ready
  obtain ⟨b, t, c, argsEq, canonical⟩ := admitted
  obtain ⟨readyB, readyT, readyC, amount, payee, readyArgs, _, _, bounded, beforeEq⟩ := ready
  have sameArgs := argsEq.symm.trans readyArgs
  simp [inputs] at sameArgs
  obtain ⟨rfl, rfl, rfl⟩ := sameArgs
  obtain ⟨registered, enteringLocked, enteringCredit, enteringPayee, _, canonicalPayee, _, _, stateEq⟩ :=
    stateOk
  have sameState := stateEq.symm.trans beforeEq
  simp [escrow] at sameState
  have payeeFits : payee < Field.modulus := by simpa only [sameState.1] using canonicalPayee
  have amountFits : amount < 2 ^ 64 := by
    unfold maxAmount at bounded
    omega
  let beneficiary : Scalar := ⟨b, by simpa only [canonical.modulus] using canonical.beneficiary⟩
  let tag : Scalar := ⟨t, by simpa only [canonical.modulus] using canonical.tag⟩
  let credential : Scalar := ⟨c, by simpa only [canonical.modulus] using canonical.credential⟩
  let locked : Scalar := ⟨amount, Nat.lt_of_lt_of_le amountFits (by decide)⟩
  let oldPayee : Scalar := ⟨payee, payeeFits⟩
  change release.run ctx arguments before = .ok (outputs, after) at sourceOk
  rw [argsEq, beforeEq] at sourceOk
  obtain ⟨p, w, decoded, sat, ran, rfl, rfl⟩ := source_executes_artifacts planBytes callBytes
    hash ctx hashes beneficiary tag credential tag locked zero oldPayee outputs after
    amountFits (by decide) planMatches callMatches sourceOk
  exact ⟨beneficiary, tag, credential, locked, oldPayee, p, w, argsEq, beforeEq, decoded, sat, ran,
    by simpa only [argsEq, beforeEq] using sourceOk⟩

end Noctium.EligibilityEscrowArtifact
