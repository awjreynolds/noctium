import proofs.ConfidentialTokenMintMemoCompleteness

namespace OpenZeppelinPort.ConfidentialTokenMintMemoCompleteness

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintNativeMeaning ConfidentialTokenMintRelation
open ConfidentialTokenMintNativeCredit (creditRows)
open ConfidentialTokenMintInputCompleteness (Inputs Bounds packed amount_exact)
open ConfidentialTokenMintCreditCompleteness (CreditData low high)
open ConfidentialTokenMintNativeMemo (pointBytes memoDomain)
open ConfidentialTokenMintSeedCompleteness (unpack)

variable {i : Inputs} {d : CreditData} {m : MemoData} {ctx : EvalContext} {w : Witness}

private theorem mask_preimage {bs : List Nat} (valid : ValidDigest bs) :
    preimage [.bytes32, .bytes32] [scalar (high bs), scalar (low bs), zero,
      scalar 1103048239405130810666500101895101751742126671] = some (bs ++ memoDomain) := by
  have tag : preimage [.bytes32] [zero,
      scalar 1103048239405130810666500101895101751742126671] = some memoDomain := rfl
  obtain ⟨lo, hi, bytes⟩ := unpack valid
  rw [preimage, ite_eq_left ⟨hi, lo⟩, tag, Option.map_some]
  exact congrArg (fun xs => some (xs ++ memoDomain)) bytes.symm

/-- The seven ECDH and hash rows and the two memo output rows use the same
source oracle answers. The two intervening coordinate rows belong to credit. -/
theorem rows_hold {hash : Hash} (b : Bounds ctx i) (r : Ready ctx i d m)
    (input : ConfidentialTokenMintInputCompleteness.Bound i d.amountPoint w)
    (credit : ConfidentialTokenMintCreditCompleteness.Bound i d w) (bound : Bound i m w) :
    ∀ row ∈ (creditRows.drop 27).take 7 ++ creditRows.drop 36, Holds ctx hash w row := by
  intro row h
  simp only [creditRows, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Holds, credit.h81, bound.h100]
    exact ⟨r.ephemeral, r.validEphemeral⟩
  · simp only [Holds, input.key, credit.h81, bound.h101]
    exact ⟨b.key, r.shared, r.validShared⟩
  · simp only [Holds, bound.h101, bound.h102, bound.h103,
      scalar_no_wrap _ r.validShared.1, scalar_no_wrap _ r.validShared.2.1]
    exact ⟨r.validShared, trivial⟩
  · simp only [Holds, bound.h104]
    refine ⟨pointBytes m.shared, ?_, r.first, r.firstValid⟩
    simp [preimage, pointBytes, Operand.read, bound.h102, bound.h103,
      scalar_no_wrap _ r.validShared.1, scalar_no_wrap _ r.validShared.2.1]
  · simp only [Holds, bound.h104, bound.h105, bound.h106]
    exact ⟨r.firstValid, unpack r.firstValid⟩
  · simp only [Holds, bound.h107]
    refine ⟨m.pointDigest ++ memoDomain, ?_, r.second, r.secondValid⟩
    simp only [List.map_cons, List.map_nil, Operand.read, bound.h106, bound.h105]
    exact mask_preimage r.firstValid
  · simp only [Holds, bound.h107, bound.h108, bound.h109]
    exact ⟨r.secondValid, unpack r.secondValid⟩
  · simp only [Holds, bound.h100, bound.h114, bound.h115,
      scalar_no_wrap _ r.validEphemeral.1, scalar_no_wrap _ r.validEphemeral.2.1]
    exact ⟨r.validEphemeral, trivial⟩
  · have small : low m.maskDigest < Field.modulus :=
      Nat.lt_trans (packed r.secondValid).1 (by decide)
    simp only [Holds, Instruction.Holds, Operand.read, bound.h116, input.value, bound.h108,
      amount_exact b, scalar_no_wrap _ small]

end OpenZeppelinPort.ConfidentialTokenMintMemoCompleteness
