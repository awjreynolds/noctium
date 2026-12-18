import proofs.ConfidentialTokenMintCertifiedPair

/-! Synthetic identity controls for the reviewed dispatcher. A refusing
interpreter satisfies the one-way source refinement vacuously. The fixtures
exercise equality to an explicit authority and endpoint, with provenance and
host authentication supplied outside this model. -/
namespace OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.IdentityControls

open Noctium Noctium.Verification AtomicPair
open ArtifactCertificate (Authority)
open ConfidentialTokenMintPair (Intent agrees matchesClaim)
open ConfidentialTokenMintPairExamples (ctx intent request inputs identifier before after claim replaceToken)
open Controls (expected operations certified)

private def alteredMintArtifact : Authority :=
  {expected.mint with callBytes := 1 :: expected.mint.callBytes}

private def alteredExpected : Expected := {expected with mint := alteredMintArtifact}

private theorem altered_call_bytes : alteredMintArtifact.callBytes ≠ expected.mint.callBytes := by
  intro equal
  have bytes := congrArg List.length equal
  simp [alteredMintArtifact] at bytes

private theorem altered_artifact_unavailable (context : EvalContext)
    (input : ConfidentialTokenMintInputCompleteness.Inputs) (state : LedgerState) :
    operations.mint alteredExpected.mint alteredExpected.review.token context input state = none := by
  have different : alteredMintArtifact ≠ expected.mint :=
    fun equal => altered_call_bytes (congrArg Authority.callBytes equal)
  simp [operations, alteredExpected, different]

private def refusingArtifact : Certified alteredExpected where
  operations := operations
  caller := certified.caller
  mint := ⟨by
    intro context input start outputs next alleged
    rw [altered_artifact_unavailable] at alleged
    contradiction⟩

private theorem caller_stages :
    (transition refusingArtifact ctx intent request inputs).first before.caller =
      some (claim, after.caller) := by
  simp [transition, refusingArtifact, alteredExpected, operations,
    ConfidentialTokenMintPairExamples.source_calls.2.2.1, Except.toOption]

/-- Only the mint call artifact changes. The host still admits the intent and
the caller still stages its expected successor. The exact dispatcher refuses
the substituted mint artifact. -/
theorem substituted_mint_artifact_refused :
    alteredExpected.mint.callBytes ≠ expected.mint.callBytes ∧
    alteredExpected.review.admits identifier intent = Bool.true ∧
    agrees intent request inputs = Bool.true ∧ matchesClaim ctx intent inputs claim = Bool.true ∧
    (transition refusingArtifact ctx intent request inputs).first before.caller =
      some (claim, after.caller) ∧
    (transition refusingArtifact ctx intent request inputs).second claim before.callee = none ∧
    commitCertified refusingArtifact ctx intent request inputs identifier Bool.true before = none ∧
    settleCertified refusingArtifact ctx intent request inputs identifier Bool.true before = before := by
  have second : (transition refusingArtifact ctx intent request inputs).second claim before.callee =
      none := by
    simp [transition, refusingArtifact, altered_artifact_unavailable]
  have refused : commitCertified refusingArtifact ctx intent request inputs identifier Bool.true before =
      none := by
    change commit (transition refusingArtifact ctx intent request inputs) identifier
      (Bool.true && alteredExpected.review.admits identifier intent) before = none
    rw [show alteredExpected.review.admits identifier intent = Bool.true from rfl]
    have fresh : identifier ∉ before.spent := by decide
    simp [commit, guard, fresh, caller_stages, second]
  exact ⟨altered_call_bytes, rfl, rfl, rfl, caller_stages, second, refused, unchanged _ refused⟩

private def changedKey : Intent :=
  replaceToken {intent.token with verifierKeyDigest := 33 :: List.replicate 31 0}

/-- The token address, profile, operation and all request values agree. A
different offered verifier key fails admission even when the ordered token
endpoint lists the same different key. -/
theorem substituted_verifier_key_refused :
    changedKey.token.verifierKeyDigest ≠ intent.token.verifierKeyDigest ∧
    agrees changedKey request inputs = Bool.true ∧
    matchesClaim ctx changedKey inputs claim = Bool.true ∧
    expected.review.admits identifier changedKey = Bool.false ∧
    commitCertified certified ctx changedKey request inputs identifier Bool.true before = none ∧
    settleCertified certified ctx changedKey request inputs identifier Bool.true before = before := by
  have unadmitted : expected.review.admits identifier changedKey = Bool.false := rfl
  have refused : commitCertified certified ctx changedKey request inputs identifier Bool.true before =
      none := by
    change commit (transition certified ctx changedKey request inputs) identifier
      (Bool.true && expected.review.admits identifier changedKey) before = none
    rw [unadmitted]
    rfl
  exact ⟨by decide, rfl, rfl, unadmitted, refused, unreviewed unadmitted⟩

end OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.IdentityControls
