import proofs.ConfidentialTokenBurnFromNativeOwner
import proofs.ConfidentialTokenMintNativeMemo

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeMemo

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness preimage digest_roundtrip ValidDigest)
open ConfidentialTokenMintNativeMemo (pointBytes low31 pack_le)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)

def domain : List Nat := "OZ_CFT_escrow_owner_v1".toList.map Char.toNat ++ List.replicate 10 0
def tag := scalar 18506078637128004343422727035047959575288342084803151

def rows : List Step :=
  [.shared (.mulGenerator "%v232" "%v247"),
   .shared (.pointMul "%v0" "%v232" "%v248"),
   .shared (.intoCoordinates "%v248" "%v249" "%v250"),
   .shared (.persistentHash [.field, .field] [.reference "%v249", .reference "%v250"] "%v251"),
   .shared (.bytesIntoNatives "%v251" "%v252" "%v253"),
   .shared (.persistentHash [.bytes32, .bytes32]
     [.reference "%v253", .reference "%v252", .immediate zero, .immediate tag] "%v254"),
   .shared (.bytesIntoNatives "%v254" "%v255" "%v256")]

abbrev Layout (steps : List Step) : Prop :=
  FullCircuit.pick steps (List.range' 466 7) = rows

variable {ctx : EvalContext} {hash : Hash} {w : Witness}
  {steps : List Step} {streams : InputStreams}

private theorem mask_input {lo hi : Scalar} {digest : List Nat}
    (pair : preimage [.bytes32] [hi, lo] = some digest) :
    preimage [.bytes32, .bytes32] [hi, lo, zero, tag] = some (digest ++ domain) := by
  have padding : preimage [.bytes32] [zero, tag] = some domain := by rfl
  by_cases bounds : hi.val < 256 ∧ lo.val < 2 ^ 248
  · simp [preimage, bounds] at pair
    rw [← pair, preimage, ite_eq_left bounds, padding]
    rfl
  · simp [preimage, bounds] at pair

structure Mask (ctx : EvalContext) (w : Witness) : Prop where
  ephemeral : ctx.jubjub.mulGenerator (w.exponent "%v232").val = .ok (w.point "%v247")
  shared : ctx.jubjub.mul ((w.native Registration.ox).val, (w.native Registration.oy).val)
    (w.exponent "%v232").val = .ok (w.point "%v248")
  pointHash : ctx.persistentHash32 (pointBytes (w.point "%v248")) = .ok (w.digest "%v251")
  pointDigest : ValidDigest (w.digest "%v251")
  maskHash : ctx.persistentHash32 (w.digest "%v251" ++ domain) = .ok (w.digest "%v254")
  maskDigest : ValidDigest (w.digest "%v254")
  limb : (w.native "%v255").val = low31 (w.digest "%v254")
  masked : (w.native "%v276").val =
    (w.native NativeEscrow.remainder).val + low31 (w.digest "%v254")

theorem derive (full : FullCircuit.Layout steps) (record : NativeRecord.Layout steps)
    (layout : Layout steps) (sat : FullCircuit.Satisfies ctx hash steps w streams) :
    Mask ctx w := by
  have h := NativeRecord.selected sat layout
  simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_implies] at h
  obtain ⟨gen, shared, coord, ⟨bytes1, pre1, hash1, valid1⟩, packed,
    ⟨bytes2, pre2, hash2, valid2⟩, ⟨_, small, _, limbs⟩, _⟩ := h
  have key := (NativeRecord.registered_keys full record sat).2
  have pointEq : pointBytes (w.point "%v248") = bytes1 := by
    rw [← coord.2]
    simpa [pointBytes, preimage, Operand.read] using pre1
  have pair := digest_roundtrip (ctx := ctx) (hash := hash) (w := w)
    (src := "%v251") (lo := "%v252") (hi := "%v253") packed
  have domainEq := Option.some.inj (pre2.symm.trans (mask_input pair))
  obtain ⟨packedValue, len⟩ := pack_le (w.native "%v255").val 31 small
  have mask : (w.native "%v255").val = low31 (w.digest "%v254") := by
    rw [low31, limbs, List.take_left' len, packedValue]
  rw [← pointEq] at hash1
  rw [domainEq] at hash2
  refine ⟨gen.1, by rw [key]; exact shared.2.1, hash1, valid1, hash2, valid2, mask, ?_⟩
  have producers := (FullCircuit.derive full sat).producers
  simp only [NativeEscrow.producers, List.forall_mem_cons] at producers
  obtain ⟨_, _, width, _, _, _, _, _, sum, _⟩ := producers
  change (w.native NativeEscrow.remainder).val < 2 ^ 128 at width
  change (w.native "%v255").val < 2 ^ 248 at small
  change w.native "%v276" =
    scalar ((w.native NativeEscrow.remainder).val + (w.native "%v255").val) at sum
  have bound : 2 ^ 128 + 2 ^ 248 < Field.modulus := by decide
  rw [sum, scalar_no_wrap _ (Nat.lt_trans (Nat.add_lt_add width small) bound), mask]

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match Relation.decodeBytes bytes with
  | .ok steps => decide (NativeOwner.Checked steps ∧ Layout steps)
  | .error _ => Bool.false

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    ∃ steps, Relation.decodeBytes bytes = .ok steps ∧ NativeOwner.Checked steps ∧ Layout steps := by
  unfold check at checked
  split at checked
  · exact ⟨_, by assumption, of_decide_eq_true checked⟩
  · contradiction

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  let bytes := (← IO.FS.readBinFile file).data.toList
  unless check bytes do throw <| IO.userError "wrong burnFrom memo layout"
  let json ← IO.ofExcept (ArtifactBytes.parseWithLimit (96 * 1024) bytes)
  let root ← IO.ofExcept json.getObj?
  let body ← IO.ofExcept (NativeRelationJson.arrayField json "instructions")
  for (i, key, v) in [(466, "scalar", Lean.Json.str "%v228"), (467, "a", .str "%v142"),
      (469, "inputs", Lean.toJson ["%v250", "%v249"]),
      (471, "inputs", Lean.toJson ["%v253", "%v252", "0x00", "0x01"]),
      (472, "bytes", .str "%v251")] do
    let some row := body[i]? | throw <| IO.userError "missing memo target"
    let obj ← IO.ofExcept row.getObj?
    let changed := body.set! i (.obj (obj.insert key v))
    let decoded ← IO.ofExcept (Relation.decode (.obj (root.insert "instructions" (.arr changed))))
    unless decide (NativeOwner.Checked decoded) do throw <| IO.userError "mutation altered a prior layout"
    if decide (Layout decoded) then throw <| IO.userError s!"accepted memo drift at {i}"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeMemo
