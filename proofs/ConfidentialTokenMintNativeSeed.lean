import proofs.ConfidentialTokenMintNativeMeaning

namespace OpenZeppelinPort.ConfidentialTokenMintNativeSeed

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning

private def byteName (i : Nat) := s!"%input_$helper8_byte_{i}"

private def accumulated : Nat → String
  | 0 => byteName 30
  | i + 1 => s!"%v{15 + 2 * i}"

private def shifted (i : Nat) := s!"%v{14 + 2 * i}"

/-- Begin with byte 30, then multiply by 256 and add the next lower byte.
Byte 31 is already the high FAB chunk and bypasses these 30 rounds. -/
def packingRound (i : Nat) : List Row :=
  [.scalar (.mul (.immediate (scalar 256)) (.reference (accumulated i)) (shifted i)),
   .scalar (.add (.reference (byteName (29 - i))) (.reference (shifted i)) (accumulated (i + 1)))]

def packingRows : List Row := (List.range 30).flatMap packingRound

def epochRows : List Row :=
  [.persistentHash [.field] [.reference "%input_epoch"] "%v11",
   .bytesIntoNatives "%v11" "%v12" "%v13"]

def balanceTag : Scalar := scalar 2056401119186427735654428922180195
def memoTag : Scalar := scalar 134707374926153943311807075

def balanceDomain : List Nat := "credit_balance".toList.map Char.toNat ++ List.replicate 18 0
def memoDomain : List Nat := "credit_memo".toList.map Char.toNat ++ List.replicate 21 0

def deriveRows (tag : Scalar) (digest lo hi exponent : String) : List Row :=
  [.persistentHash [.bytes32, .bytes32, .bytes32, .bytes32]
    [.reference (byteName 31), .reference "%v73", .immediate zero, .immediate tag,
     .reference "%input_recipient_call_chunk_0", .reference "%input_recipient_call_chunk_1",
     .reference "%v13", .reference "%v12"] digest,
   .bytesIntoNatives digest lo hi,
   .scalarFromNative (.reference lo) exponent]

abbrev SeedLayout (program : MintProgram) : Prop :=
  (program.rows.drop 89).take 2 = epochRows ∧
  (program.rows.drop 91).take 60 = packingRows ∧
  (program.rows.drop 151).take 3 = deriveRows balanceTag "%v74" "%v75" "%v76" "%v77" ∧
  (program.rows.drop 154).take 3 = deriveRows memoTag "%v78" "%v79" "%v80" "%v81"

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  ConfidentialTokenMintNativeMeaning.check bytes &&
    match decode (ArtifactBytes.tree bytes) with
    | .ok program => decide (SeedLayout program)
    | .error _ => Bool.false

variable {ctx : EvalContext} {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p) :
    ArtifactBytes.parse bytes = .ok (ArtifactBytes.tree bytes) ∧ Layout p ∧ SeedLayout p := by
  obtain ⟨typed, found⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨parsed, program, hp, _, _, _, layout⟩ := ConfidentialTokenMintNativeMeaning.check_sound typed
  rw [decoded] at found hp
  cases Except.ok.inj hp
  exact ⟨parsed, layout, of_decide_eq_true found⟩

private def partialBytes (w : Witness) : Nat → List Nat
  | 0 => [(w.native (byteName 30)).val]
  | i + 1 => (w.native (byteName (29 - i))).val :: partialBytes w i

private theorem seed_bound (layout : Layout p) (sat : Satisfies ctx hash p w args streams groups)
    (i : Nat) (hi : i < 32) : (w.native (byteName i)).val < 256 := by
  obtain ⟨_, _, ordered, bounded, _⟩ := typed_inputs layout sat
  apply bounded
  rw [ordered]
  exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_range.mpr hi))

private theorem round_bound (layout : Layout p) (seed : SeedLayout p)
    (sat : Satisfies ctx hash p w args streams groups) (n : Nat) (hn : n ≤ 30) :
    (w.native (accumulated n)).val < 256 ^ (n + 1) ∧
    littleEndian (w.native (accumulated n)).val (n + 1) = partialBytes w n := by
  induction n with
  | zero =>
    have h := seed_bound layout sat 30 (by decide)
    exact ⟨h, by simp [accumulated, littleEndian, partialBytes, Nat.mod_eq_of_lt h]⟩
  | succ i ih =>
    obtain ⟨small, previous⟩ := ih (by omega)
    have holds : ∀ r ∈ packingRound i, Holds ctx hash w r := by
      intro r hr
      have mem : r ∈ packingRows := List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), hr⟩
      rw [← seed.2.1] at mem
      exact sat.constraints r (List.mem_of_mem_drop (List.mem_of_mem_take mem))
    have mul := holds (.scalar (.mul (.immediate (scalar 256)) (.reference (accumulated i))
      (shifted i))) (by simp [packingRound])
    have add := holds (.scalar (.add (.reference (byteName (29 - i))) (.reference (shifted i))
      (accumulated (i + 1)))) (by simp [packingRound])
    have bound := seed_bound layout sat (29 - i) (by omega)
    have wide : 256 ^ (i + 1 + 1) < Field.modulus :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show i + 1 + 1 ≤ 31 by omega))
        (by decide)
    rw [Nat.pow_succ] at wide
    simp only [Holds, Instruction.Holds, Operand.read, show (scalar 256).val = 256 by decide] at mul add
    rw [mul, scalar_no_wrap _ (by omega)] at add
    have result := congrArg Fin.val add
    rw [scalar_no_wrap _ (by omega)] at result
    rw [result, Nat.pow_succ]
    refine ⟨by omega, ?_⟩
    rw [littleEndian, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt bound, Nat.zero_add, previous]
    rfl

/-- The FAB pair names all and only the 32 ordered private input bytes.
Every intermediate accumulation fits the native field before reduction. -/
theorem seed_preimage (layout : Layout p) (seed : SeedLayout p)
    (sat : Satisfies ctx hash p w args streams groups) :
    preimage [.bytes32] [w.native "%input_$helper8_byte_31", w.native "%v73"] =
      some (streams.privateValues.map Fin.val) := by
  obtain ⟨low, bytes⟩ := round_bound layout seed sat 30 (by decide)
  have high := seed_bound layout sat 31 (by decide)
  change (w.native "%v73").val < 2 ^ 248 at low
  change littleEndian (w.native "%v73").val 31 = partialBytes w 30 at bytes
  change (w.native "%input_$helper8_byte_31").val < 256 at high
  obtain ⟨_, _, ordered, _⟩ := typed_inputs layout sat
  rw [ordered]
  simp only [preimage, ite_eq_left (And.intro high low), bytes]
  rfl

def recipientBytes (w : Witness) : List Nat :=
  littleEndian (w.native "%input_recipient_call_chunk_1").val 31 ++
    [(w.native "%input_recipient_call_chunk_0").val]

theorem prepend_atom {hi lo : Scalar} {piece tail : List Nat} {rest : List Noctium.Zkir.HashAtom}
    {values : List Scalar} (first : preimage [.bytes32] [hi, lo] = some piece)
    (remaining : preimage rest values = some tail) :
    preimage (.bytes32 :: rest) (hi :: lo :: values) = some (piece ++ tail) := by
  by_cases bounds : hi.val < 256 ∧ lo.val < 2 ^ 248
  · simp [preimage, bounds] at first
    rw [← first]
    simp [preimage, bounds, remaining]
  · simp [preimage, bounds] at first

/-- These are the actual ASCII domain tags with right-zero padding to 32 bytes. -/
theorem domain_bytes :
    preimage [.bytes32] [zero, balanceTag] = some balanceDomain ∧
    preimage [.bytes32] [zero, memoTag] = some memoDomain := by
  constructor <;> rfl

theorem epoch_hash (seed : SeedLayout p) (sat : Satisfies ctx hash p w args streams groups) :
    ctx.persistentHash32 (littleEndian (w.native "%input_epoch").val 32) = .ok (w.digest "%v11") ∧
    ValidDigest (w.digest "%v11") ∧
    preimage [.bytes32] [w.native "%v13", w.native "%v12"] = some (w.digest "%v11") := by
  have holds : ∀ r ∈ epochRows, Holds ctx hash w r := by
    rw [← seed.1]
    exact fun r h => sat.constraints r (List.mem_of_mem_drop (List.mem_of_mem_take h))
  obtain ⟨bytes, source, digest, valid⟩ :=
    holds (.persistentHash [.field] [.reference "%input_epoch"] "%v11") (by simp [epochRows])
  simp [preimage, Operand.read] at source
  rw [← source] at digest
  exact ⟨digest, valid, digest_roundtrip
    (holds (.bytesIntoNatives "%v11" "%v12" "%v13") (by simp [epochRows]))⟩

/-- The scalar is exactly the little-endian low 31 bytes. No reduction is
needed because every 248-bit value lies below the Jubjub scalar order. -/
def Derived (ctx : EvalContext) (w : Witness) (streams : InputStreams)
    (domain : List Nat) (digest exponent : String) : Prop :=
  ctx.persistentHash32 (streams.privateValues.map Fin.val ++ domain ++ recipientBytes w ++
    w.digest "%v11") = .ok (w.digest digest) ∧
  ValidDigest (w.digest digest) ∧
  (w.exponent exponent).val < 2 ^ 248 ∧
  (w.digest digest).take 31 = littleEndian (w.exponent exponent).val 31

private theorem littleEndian_length (v n : Nat) : (littleEndian v n).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp only [littleEndian, List.length_cons, ih]

private theorem derive (layout : Layout p) (seed : SeedLayout p)
    (sat : Satisfies ctx hash p w args streams groups)
    (tag : Scalar) (domain : List Nat) (digest lo hi exponent : String)
    (tagBytes : preimage [.bytes32] [zero, tag] = some domain)
    (rows : ∀ r ∈ deriveRows tag digest lo hi exponent, Holds ctx hash w r) :
    Derived ctx w streams domain digest exponent := by
  have packed := seed_preimage layout seed sat
  obtain ⟨hhi, hlo, _⟩ := typed_inputs layout sat
  have recipient : preimage [.bytes32] [w.native "%input_recipient_call_chunk_0",
      w.native "%input_recipient_call_chunk_1"] = some (recipientBytes w) := by
    simp [preimage, hhi, hlo, recipientBytes]
  have epoch := (epoch_hash seed sat).2.2
  have pre := prepend_atom packed (prepend_atom tagBytes (prepend_atom recipient epoch))
  unfold deriveRows at rows
  have hashed := rows _ List.mem_cons_self
  have splitBytes := rows _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have converted := rows _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨bytes, inputs, result, valid⟩ := hashed
  have equal : bytes = streams.privateValues.map Fin.val ++
      (domain ++ (recipientBytes w ++ w.digest "%v11")) := Option.some.inj (inputs.symm.trans pre)
  rw [equal] at result
  obtain ⟨_, low, _, digestEq⟩ := splitBytes
  change (w.exponent exponent).val = (w.native lo).val % Jubjub.scalarOrder at converted
  have order : 2 ^ 248 < Jubjub.scalarOrder := by decide
  rw [Nat.mod_eq_of_lt (Nat.lt_trans low order)] at converted
  refine ⟨by simpa only [List.append_assoc] using result, valid, converted ▸ low, ?_⟩
  rw [converted, digestEq]
  exact List.take_left' (littleEndian_length _ _)

theorem checked_derivations {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    Derived ctx w streams balanceDomain "%v74" "%v77" ∧
    Derived ctx w streams memoDomain "%v78" "%v81" := by
  obtain ⟨_, layout, seed⟩ := check_sound checked decoded
  constructor
  · apply derive layout seed sat balanceTag balanceDomain "%v74" "%v75" "%v76" "%v77" domain_bytes.1
    rw [← seed.2.2.1]
    exact fun r h => sat.constraints r (List.mem_of_mem_drop (List.mem_of_mem_take h))
  · apply derive layout seed sat memoTag memoDomain "%v78" "%v79" "%v80" "%v81" domain_bytes.2
    rw [← seed.2.2.2]
    exact fun r h => sat.constraints r (List.mem_of_mem_drop (List.mem_of_mem_take h))

private def setField (raw : Lean.Json) (name : String) (value : Lean.Json) : Except String Lean.Json := do
  return .obj ((← raw.getObj?).insert name value)

private def rejectMutation (json : Lean.Json) (rows : Array Lean.Json) (label : String) : IO Unit := do
  let altered ← IO.ofExcept (setField json "instructions" (.arr rows))
  let bytes := altered.pretty.toUTF8.data.toList
  unless ConfidentialTokenMintNativeMeaning.check bytes do
    throw (IO.userError s!"{label} failed before the seed derivation check")
  if check bytes then throw (IO.userError s!"accepted {label}")

/-- The altered multiplier and swapped tags preserve all wire types, input
widths and supply rows. Only the seed derivation check rejects them here. -/
def run (zkirPath : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile zkirPath).data.toList
  unless check bytes do throw (IO.userError "unexpected mint seed derivation")
  let json := ArtifactBytes.tree bytes
  let rows ← IO.ofExcept (NativeRelationJson.arrayField json "instructions")
  let mul ← IO.ofExcept (setField rows[91]! "a" (.str "0x02"))
  rejectMutation json (rows.set! 91 mul) "multiply seed byte by two"
  let balance ← IO.ofExcept (rows[151]!.getObjVal? "inputs")
  let memo ← IO.ofExcept (rows[154]!.getObjVal? "inputs")
  let balanceRow ← IO.ofExcept (setField rows[151]! "inputs" memo)
  let memoRow ← IO.ofExcept (setField rows[154]! "inputs" balance)
  rejectMutation json ((rows.set! 151 balanceRow).set! 154 memoRow) "swapped mint domains"
  IO.println "mint seed: 30 packing rounds, 2 domain-separated hashes, 2 mutations rejected"

end OpenZeppelinPort.ConfidentialTokenMintNativeSeed
