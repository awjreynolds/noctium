import proofs.ConfidentialTokenMintNativeCredit
import proofs.ConfidentialTokenMintNativeSeed
import proofs.ConfidentialTokenMintNativeGuards
import proofs.ConfidentialTokenMintNativeReads

namespace OpenZeppelinPort.ConfidentialTokenMintLayout
open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeCredit ConfidentialTokenMintNativeSeed
open ConfidentialTokenMintNativeSupply

/-- Partition all 317 rows in order. The six hash derivation rows at the
start of creditRows also receive a separate check in NativeSeed. -/
def expected : MintProgram := ⟨supplyCall.arguments,
  chunkWidths ++ (supplyProgram.instructions.take 1).map Row.scalar ++
  inputRows ++ seedRows ++ previousRows ++ epochRows ++ packingRows ++ creditRows ++
  ConfidentialTokenMintNativeGuards.expectedRows ++
  (supplyProgram.instructions.drop 3).map Row.scalar⟩

private theorem join {α : Type} {xs front back : List α} (i n : Nat)
    (head : (xs.drop i).take n = front) (tail : xs.drop (i+n) = back) :
    xs.drop i = front ++ back := by
  rw [← head, ← tail, ← List.drop_drop, List.take_append_drop]

/-- Fix the entire typed program from the same byte checks used by the
semantic lemmas. There is no unconstrained gap between slices. -/
theorem exact_program {bytes : ArtifactBytes.Bytes}
    (credit : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (seed : ConfidentialTokenMintNativeSeed.check bytes = Bool.true)
    (guards : ConfidentialTokenMintNativeGuards.check bytes = Bool.true) :
    ArtifactBytes.parse bytes = .ok (ArtifactBytes.tree bytes) ∧
    decode (ArtifactBytes.tree bytes) = .ok expected := by
  obtain ⟨base, p, decoded, key, prior, encryption⟩ :=
    ConfidentialTokenMintNativeCredit.check_sound credit
  obtain ⟨parsed, q, decoded', header, count, selected, layout⟩ :=
    ConfidentialTokenMintNativeMeaning.check_sound base
  rw [decoded] at decoded'
  cases Except.ok.inj decoded'
  obtain ⟨chunks, privateBytes, _, _, _, suffixRows⟩ := layout
  obtain ⟨_, _, epoch, packing, _⟩ := ConfidentialTokenMintNativeSeed.check_sound seed decoded
  obtain ⟨_, _, _, _, checks⟩ := ConfidentialTokenMintNativeGuards.check_sound guards decoded
  have amount := congrArg (List.take 1) selected
  unfold MintProgram.selected at amount
  rw [List.take_append_of_le_length (by simp [count]),
    List.take_append_of_le_length (by simp [count]), List.take_take] at amount
  have t189 := join 189 116 checks suffixRows
  have t151 := join 151 38 encryption t189
  have t91 := join 91 60 packing t151
  have t89 := join 89 2 epoch t91
  have t79 := join 79 10 prior t89
  have t15 := join 15 64 privateBytes t79
  have t3 := join 3 12 key t15
  have t2 := join 2 1 (xs := p.rows) amount t3
  have rows := (List.take_append_drop 2 p.rows).symm
  rw [chunks, t2] at rows
  refine ⟨parsed, ?_⟩
  rw [decoded]
  congr 1
  cases p
  simp only [expected, MintProgram.mk.injEq, List.append_assoc]
  exact ⟨header, rows⟩

end OpenZeppelinPort.ConfidentialTokenMintLayout
