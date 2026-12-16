import proofs.ConfidentialTokenMintPreview

namespace OpenZeppelinPort.ConfidentialTokenMintPreviewClaim

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply (uint128Max)
open ConfidentialTokenMintRelation (MintProgram decode)
open ConfidentialTokenMintNativeMeaning (Witness Satisfies ValidDigest typed_inputs littleEndian)
open ConfidentialTokenMintNativeReads (recipient)
open ConfidentialTokenMintCaller (Request Valid evaluateClaim bindings claimEffect mintSelector)
open ConfidentialTokenMintPair (Intent)
open ConfidentialTokenMintPreview (communication)

variable {zkir impact : ArtifactBytes.Bytes} {p : MintProgram}
    {ctx : EvalContext} {hash : Hash} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}
    {req : Request} {intent : Intent} {digest : Nat}

/-- The checked relation selects exactly three call wires. Their widths come
from the decoded constraints, independently of a caller request. -/
theorem checked_arguments
    (reads : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (decoded : decode (ArtifactBytes.tree zkir) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    args = [w.native "%input_recipient_call_chunk_0", w.native "%input_recipient_call_chunk_1",
      w.native "%input_value"] ∧
    (w.native "%input_recipient_call_chunk_0").val < 256 ∧
    (w.native "%input_recipient_call_chunk_1").val < 2 ^ 248 ∧
    (w.native "%input_value").val ≤ uint128Max ∧ ValidDigest (recipient w.native) := by
  obtain ⟨_, _, _, _, _, found, header, layout, covers⟩ :=
    ConfidentialTokenMintNativeReads.check_sound reads
  rw [decoded] at found
  cases found
  obtain ⟨high, low, _⟩ := typed_inputs layout sat
  refine ⟨?_, high, low, (ConfidentialTokenMintNativeReads.bounded covers sat).amount,
    ConfidentialTokenMintNativeReads.recipient_valid layout sat⟩
  rw [← sat.arguments, header]
  rfl

/-- Agreement on the unpacked recipient, amount and opening is equivalent
to equality of the ordered hash inputs. A mismatch rules out preimage
agreement even when the hash oracle admits collisions. -/
theorem checked_preimage_iff
    (reads : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (decoded : decode (ArtifactBytes.tree zkir) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups)
    (valid : ValidDigest req.recipient) (opening : Nat) :
    req.preimage = opening :: args.map Fin.val ↔
      req.recipient = recipient w.native ∧ req.value = (w.native "%input_value").val ∧
      req.opening = opening := by
  obtain ⟨wires, _, low, _, _⟩ := checked_arguments reads decoded sat
  obtain ⟨packed, size⟩ := ConfidentialTokenMintNativeMemo.pack_le _ 31 low
  rw [wires]
  simp only [Request.preimage, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  constructor
  · rintro ⟨sameOpening, highEq, lowEq, sameAmount⟩
    refine ⟨?_, sameAmount, sameOpening⟩
    have roundtrip := (ConfidentialTokenMintInputCompleteness.packed valid).2.2
    rw [lowEq, highEq] at roundtrip
    exact roundtrip.symm
  · rintro ⟨addr, amount, nonce⟩
    refine ⟨nonce, ?_, ?_, amount⟩
    · rw [addr, recipient, List.getElem?_append_right (Nat.le_of_eq size), size]
      rfl
    · rw [addr, recipient, List.take_left' size, packed]

/-- Derive the communication field and the evaluated caller claim from
any satisfying assignment of the checked mint. No source input witness or
assumption identifying packed argument wires is needed. -/
theorem checked_communication_eq_claim
    (reads : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (decoded : decode (ArtifactBytes.tree zkir) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups)
    (valid : Valid ctx req intent.token.address digest)
    (recipientEq : req.recipient = recipient w.native)
    (amountEq : req.value = (w.native "%input_value").val)
    (openingEq : req.opening = intent.opening)
    (nonzero : intent.opening ≠ 0) :
    communication ctx intent.opening args = some (scalar digest) ∧
    evaluateClaim ctx (bindings req intent.token.address) claimEffect =
      .ok ⟨intent.token.address, mintSelector, (scalar digest).val⟩ := by
  have preimage := (checked_preimage_iff reads decoded sat valid.recipient intent.opening).mpr
    ⟨recipientEq, amountEq, openingEq⟩
  have small := valid.opening
  rw [openingEq] at small
  constructor
  · simp [communication, guard, Nat.pos_of_ne_zero nonzero, small, ← preimage,
      valid.hashed, Except.toOption, valid.digestRange]
  · rw [show (scalar digest).val = digest from Nat.mod_eq_of_lt valid.digestRange]
    exact ConfidentialTokenMintCaller.claim_prepared valid

end OpenZeppelinPort.ConfidentialTokenMintPreviewClaim
