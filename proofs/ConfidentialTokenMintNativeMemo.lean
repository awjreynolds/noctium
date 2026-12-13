import proofs.ConfidentialTokenMintNativeCredit
import proofs.ConfidentialTokenMintNativeSeed
import proofs.ConfidentialTokenMintNativeGuards

namespace OpenZeppelinPort.ConfidentialTokenMintNativeMemo

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeCredit

variable {ctx : EvalContext} {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}
    {bytes : ArtifactBytes.Bytes}

def memoPoint (w : Witness) := coordinates w "%v114" "%v115"

def memoDomain : List Nat := "OZ_CFT_ecdh_memo_v1".toList.map Char.toNat ++ List.replicate 13 0

def pointBytes (point : Nat × Nat) : List Nat :=
  littleEndian point.1 32 ++ littleEndian point.2 32

def low31 (bytes : List Nat) : Nat := NativeRelationJson.littleEndianValue (bytes.take 31)

/-- The same nonzero scalar produces the ephemeral point and the shared
point. The memo mask hashes the shared affine coordinates, followed by a
second hash of the first digest and the padded domain. -/
structure MemoCiphertext (ctx : EvalContext) (w : Witness) : Prop where
  nonzero : (w.exponent "%v81").val ≠ 0
  ephemeral : ctx.jubjub.mulGenerator (w.exponent "%v81").val = .ok (memoPoint w)
  shared : ctx.jubjub.mul (publicKey w) (w.exponent "%v81").val = .ok (w.point "%v101")
  pointHash : ctx.persistentHash32 (pointBytes (w.point "%v101")) = .ok (w.digest "%v104")
  pointDigest : ValidDigest (w.digest "%v104")
  maskHash : ctx.persistentHash32 (w.digest "%v104" ++ memoDomain) = .ok (w.digest "%v107")
  maskDigest : ValidDigest (w.digest "%v107")
  mask : (w.native "%v108").val = low31 (w.digest "%v107")
  amount : (w.native "%v116").val = (w.native "%input_value").val + low31 (w.digest "%v107")

private theorem at_row {offset count : Nat} {rows : List Row}
    (slice : (p.rows.drop offset).take count = rows)
    (sat : Satisfies ctx hash p w args streams groups)
    (i : Nat) (row : Row) (eq : rows[i]? = some row) : Holds ctx hash w row := by
  have mem := List.mem_of_getElem? eq
  rw [← slice] at mem
  exact sat.constraints _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))

private theorem pack_le (n k : Nat) (fits : n < 256 ^ k) :
    NativeRelationJson.littleEndianValue (littleEndian n k) = n ∧
      (littleEndian n k).length = k := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simp at fits; omega
    subst n
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    have small : n / 256 < 256 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [Nat.pow_succ] using fits)
    obtain ⟨value, len⟩ := ih _ small
    simp only [littleEndian, NativeRelationJson.littleEndianValue, value, List.length_cons, len]
    exact ⟨Nat.mod_add_div n 256, trivial⟩

private def memoTag := scalar 1103048239405130810666500101895101751742126671

private theorem mask_input {lo hi : Scalar} {digest : List Nat}
    (pair : preimage [.bytes32] [hi, lo] = some digest) :
    preimage [.bytes32, .bytes32] [hi, lo, zero, memoTag] = some (digest ++ memoDomain) := by
  have tag : preimage [.bytes32] [zero, memoTag] = some memoDomain := by rfl
  by_cases bounds : hi.val < 256 ∧ lo.val < 2 ^ 248
  · simp [preimage, bounds] at pair
    rw [← pair, preimage, ite_eq_left bounds, tag]
    rfl
  · simp [preimage, bounds] at pair

theorem checked_memo (checked : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) : MemoCiphertext ctx w := by
  obtain ⟨_, actual, parsed, keyRows, _, rows⟩ := ConfidentialTokenMintNativeCredit.check_sound checked
  rw [decoded] at parsed
  cases Except.ok.inj parsed
  have key : w.point "%v0" = publicKey w :=
    (at_row keyRows sat 2 (.fromCoordinates (.reference "%input_recipientPk_x")
      (.reference "%input_recipientPk_y") "%v0") rfl).1
  have generator := (at_row rows sat 27 (.mulGenerator "%v81" "%v100") rfl).1
  have shared := (at_row rows sat 28 (.pointMul "%v0" "%v81" "%v101") rfl).2.1
  have coords := (at_row rows sat 29 (.intoCoordinates "%v101" "%v102" "%v103") rfl).2
  obtain ⟨bytes1, pre1, hash1, valid1⟩ := at_row rows sat 30
    (.persistentHash [.field, .field] [.reference "%v102", .reference "%v103"] "%v104") rfl
  have packed := digest_roundtrip (at_row rows sat 31 (.bytesIntoNatives "%v104" "%v105" "%v106") rfl)
  obtain ⟨bytes2, pre2, hash2, valid2⟩ := at_row rows sat 32 (.persistentHash [.bytes32, .bytes32]
    [.reference "%v106", .reference "%v105", .immediate zero, .immediate memoTag] "%v107") rfl
  obtain ⟨_, small, _, limbs⟩ := at_row rows sat 33 (.bytesIntoNatives "%v107" "%v108" "%v109") rfl
  have memo : memoPoint w = w.point "%v100" :=
    (at_row rows sat 36 (.intoCoordinates "%v100" "%v114" "%v115") rfl).2
  have sum := at_row rows sat 37
    (.scalar (.add (.reference "%input_value") (.reference "%v108") "%v116")) rfl
  have pointEq : pointBytes (w.point "%v101") = bytes1 := by
    rw [← coords]
    simpa [pointBytes, preimage, Operand.read] using pre1
  have domainEq := Option.some.inj (pre2.symm.trans (mask_input packed))
  obtain ⟨packedValue, len⟩ := pack_le (w.native "%v108").val 31 small
  have mask : (w.native "%v108").val = low31 (w.digest "%v107") := by
    rw [low31, limbs, List.take_left' len, packedValue]
  rw [key] at shared
  rw [← memo] at generator
  rw [← pointEq] at hash1
  rw [domainEq] at hash2
  refine ⟨(checked_credit_masks checked decoded sat).2, generator, shared, hash1, valid1,
    hash2, valid2, mask, ?_⟩
  have amount := (checked_mint_credit checked decoded sat).1
  unfold uint128Max at amount
  have bound : 2 ^ 128 + 2 ^ 248 < Field.modulus := by decide
  simp only [Holds, Instruction.Holds, Operand.read] at sum
  rw [sum, scalar_no_wrap _ (by omega), ← mask]

private def fieldTag := scalar (Field.modulus - 2)

def memoFields (w : Witness) : List Scalar :=
  [scalar 17, scalar 51, one, scalar 3, fieldTag, fieldTag, fieldTag,
   w.native "%v114", w.native "%v115", w.native "%v116", zero, zero]

def pendingFields (w : Witness) : List Scalar :=
  [scalar 17, one, scalar 4, fieldTag, fieldTag, fieldTag, fieldTag,
   w.native "%v110", w.native "%v111", w.native "%v112", w.native "%v113"]

private theorem impact_count (rows : List Row) (assignment : Assignment) :
    (rows.filterMap (impactFields assignment)).length = rows.countP isImpact := by
  rw [List.length_filterMap_eq_countP]
  have h : (fun row => (impactFields assignment row).isSome) = isImpact := by
    funext row
    cases row with
    | scalar ins => cases ins <;> rfl
    | _ => rfl
  rw [h]

/-- Two unconditional public groups expose the six result coordinates and
amount in their actual order. Skipped earlier resets still occupy slots. -/
theorem checked_output_groups (checked : ConfidentialTokenMintNativeGuards.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    groups[56]? = some (memoFields w) ∧ groups[67]? = some (pendingFields w) := by
  obtain ⟨_, layout, _, _, rows⟩ := ConfidentialTokenMintNativeGuards.check_sound checked decoded
  have count := layout.2.2.2.2.1
  have width : ConfidentialTokenMintNativeGuards.expectedRows.countP isImpact = 69 := by decide +kernel
  have splitRows : p.rows.take 305 =
      p.rows.take 189 ++ ConfidentialTokenMintNativeGuards.expectedRows := by
    rw [← rows]
    exact List.take_add (i := 189) (j := 116)
  rw [splitRows, List.countP_append, width] at count
  have earlier : (p.rows.take 189).filterMap (impactFields w.native) = [] :=
    List.length_eq_zero_iff.mp (by rw [impact_count]; omega)
  have full := sat.impacts
  rw [← List.take_append_drop 305 p.rows, splitRows, List.filterMap_append, List.filterMap_append,
    earlier, List.nil_append] at full
  have n : (ConfidentialTokenMintNativeGuards.expectedRows.filterMap
      (impactFields w.native)).length = 69 := by rw [impact_count, width]
  rw [← full, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  exact ⟨rfl, rfl⟩

/-- The seed, credit and output groups share a single satisfying assignment.
These equations concern ciphertext construction, without any premise about
freshness, secrecy, or successful source execution. -/
theorem checked_outputs (credit : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (seed : ConfidentialTokenMintNativeSeed.check bytes = Bool.true)
    (guards : ConfidentialTokenMintNativeGuards.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    ConfidentialTokenMintNativeSeed.Derived ctx w streams
      ConfidentialTokenMintNativeSeed.memoDomain "%v78" "%v81" ∧
    MemoCiphertext ctx w ∧
    MintCredit ctx (w.native "%input_value").val (publicKey w) (previous1 w) (previous2 w)
      (next1 w) (next2 w) (w.exponent "%v77").val ∧
    groups[56]? = some (memoFields w) ∧ groups[67]? = some (pendingFields w) :=
  ⟨(ConfidentialTokenMintNativeSeed.checked_derivations seed decoded sat).2,
    checked_memo credit decoded sat, checked_mint_credit credit decoded sat,
    checked_output_groups guards decoded sat⟩

/-- Extract the seven result values from their public field positions.
The preceding theorem verifies the complete groups, including headers. -/
def readOutputs (groups : List (List Scalar)) : Option EvalEnv := do
  let memo ← groups[56]?
  let pending ← groups[67]?
  return [("result.nextC1X", .native (← pending[7]?).val),
    ("result.nextC1Y", .native (← pending[8]?).val),
    ("result.nextC2X", .native (← pending[9]?).val),
    ("result.nextC2Y", .native (← pending[10]?).val),
    ("result.memoX", .native (← memo[7]?).val),
    ("result.memoY", .native (← memo[8]?).val),
    ("result.memoAmount", .native (← memo[9]?).val)]

theorem checked_output_bindings (checked : ConfidentialTokenMintNativeGuards.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    readOutputs groups =
      some (mintCircuitOutputs (next1 w) (next2 w) (memoPoint w) (w.native "%v116").val) := by
  obtain ⟨memo, pending⟩ := checked_output_groups checked decoded sat
  unfold readOutputs
  rw [memo, pending]
  rfl

/-- Both mutations retain field types. The first substitutes the high byte
for the low mask limb. The second publishes memo Y in the amount position. -/
def run (zkirPath : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile zkirPath).data.toList
  unless ConfidentialTokenMintNativeCredit.check bytes &&
      ConfidentialTokenMintNativeSeed.check bytes &&
      ConfidentialTokenMintNativeGuards.check bytes do
    throw (IO.userError "mint memo checks failed")
  let raw := ArtifactBytes.tree bytes
  let fields ← IO.ofExcept raw.getObj?
  let rows ← IO.ofExcept (NativeRelationJson.arrayField raw "instructions")
  let alter := fun i row =>
    (Lean.Json.obj (fields.insert "instructions" (.arr (rows.set! i row)))).compress.toUTF8.data.toList
  let sum ← IO.ofExcept rows[188]!.getObj?
  let wrongLimb := alter 188 (.obj (sum.insert "b" (.str "%v109")))
  unless ConfidentialTokenMintNativeGuards.check wrongLimb &&
      !(ConfidentialTokenMintNativeCredit.check wrongLimb) do
    throw (IO.userError "memo high-limb control failed")
  let payload ← IO.ofExcept (NativeRelationJson.arrayField rows[292]! "inputs")
  let push ← IO.ofExcept rows[292]!.getObj?
  let wrongField := alter 292 (.obj (push.insert "inputs" (.arr (payload.set! 9 (.str "%v115")))))
  unless ConfidentialTokenMintNativeCredit.check wrongField &&
      !(ConfidentialTokenMintNativeGuards.check wrongField) do
    throw (IO.userError "memo public amount control failed")
  IO.println "mint memo: public groups 56 and 67, high-limb and public amount substitutions rejected"

end OpenZeppelinPort.ConfidentialTokenMintNativeMemo
