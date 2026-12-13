import proofs.ConfidentialTokenMintNativeSeed
import proofs.ConfidentialTokenMintInputCompleteness

namespace OpenZeppelinPort.ConfidentialTokenMintSeedCompleteness

open Noctium Noctium.Verification NativeRelation NativeRelationJson
open ConfidentialTokenMintNativeMeaning ConfidentialTokenMintRelation
open ConfidentialTokenMintNativeSeed (epochRows packingRound packingRows)
open ConfidentialTokenMintInputCompleteness (Inputs)

def nativeNames : List String := (List.range 62).map fun j => s!"%v{12 + j}"
def digestNames : List String := ["%v11"]
def pointNames : List String := []
def exponentNames : List String := []

/-- After n rounds the accumulator contains seed bytes 30 - n through 30.
The first step takes the existing input byte 30, before any multiplication. -/
private def word (seed : List Nat) (n : Nat) : Nat :=
  littleEndianValue ((seed.take 31).drop (30 - n))

private def lane (i : Inputs) (epochHash : List Nat) : Nat → Scalar
  | 0 => scalar (littleEndianValue (epochHash.take 31))
  | 1 => scalar (epochHash[31]?.getD 0)
  | k + 2 =>
    if k % 2 = 0 then scalar (256 * word i.seed (k / 2))
    else scalar (word i.seed (k / 2 + 1))

/-- The overlay uses the original private bytes and the supplied epoch digest.
Only the 62 field outputs and a single digest change. -/
def install (i : Inputs) (epochHash : List Nat) (base : Witness) : Witness :=
  { base with
    native := fun n => if n ∈ nativeNames then lane i epochHash (nativeNames.idxOf n) else base.native n
    digest := fun n => if n ∈ digestNames then epochHash else base.digest n }

variable {i : Inputs} {amount : Nat × Nat} {w base : Witness} {ctx : EvalContext}
    {epochHash : List Nat} {name : String}

theorem native_frame (outside : name ∉ nativeNames) :
    (install i epochHash base).native name = base.native name := ite_eq_right outside

theorem digest_frame (outside : name ∉ digestNames) :
    (install i epochHash base).digest name = base.digest name := ite_eq_right outside

theorem point_frame (name : String) :
    (install i epochHash base).point name = base.point name := rfl

theorem exponent_frame (name : String) :
    (install i epochHash base).exponent name = base.exponent name := rfl

structure Bound (i : Inputs) (epochHash : List Nat) (w : Witness) : Prop where
  digest : w.digest "%v11" = epochHash
  native : ∀ j : Nat, j < 62 → w.native s!"%v{12 + j}" = lane i epochHash j

theorem installed (i : Inputs) (epochHash : List Nat) (base : Witness) :
    Bound i epochHash (install i epochHash base) := by
  refine ⟨rfl, ?_⟩
  intro j bound
  have size : j < nativeNames.length := by simp [nativeNames, bound]
  have wire : nativeNames[j] = s!"%v{12 + j}" := by simp [nativeNames]
  have mem : nativeNames[j] ∈ nativeNames := List.getElem_mem size
  have distinct : nativeNames.Nodup := by decide +kernel
  rw [← wire]
  simp only [install, ite_eq_left mem, distinct.idxOf_getElem]

theorem Bound.transfer (bound : Bound i epochHash w)
    (fields : ∀ n ∈ nativeNames, w.native n = base.native n)
    (digests : ∀ n ∈ digestNames, w.digest n = base.digest n) : Bound i epochHash base := by
  refine ⟨(digests "%v11" (by decide)).symm.trans bound.digest, ?_⟩
  intro j hj
  have mem : s!"%v{12 + j}" ∈ nativeNames :=
    List.mem_map_of_mem (List.mem_range.mpr hj)
  rw [← fields _ mem, bound.native j hj]

private theorem byte_at (input : ConfidentialTokenMintInputCompleteness.Bound i amount w)
    (valid : ValidDigest i.seed) (j : Nat) (hj : j < 32) :
    w.native s!"%input_$helper8_byte_{j}" = scalar (i.seed[j]?.getD 0) := by
  have h := congrArg (fun l => l[j]?) input.seed
  have inRange : j < i.seed.length := by rw [valid.1]; exact hj
  simp [seedNames, List.getElem?_eq_getElem inRange, hj] at h ⊢
  exact h

private theorem even_lane (bound : Bound i epochHash w) (n : Nat) (hn : n < 30) :
    w.native s!"%v{14 + 2 * n}" = scalar (256 * word i.seed n) := by
  have eq := bound.native (2 * n + 2) (by omega)
  rw [show 12 + (2 * n + 2) = 14 + 2 * n by omega, lane,
    ite_eq_left (by omega), show 2 * n / 2 = n by omega] at eq
  exact eq

private theorem odd_lane (bound : Bound i epochHash w) (n : Nat) (hn : n < 30) :
    w.native s!"%v{15 + 2 * n}" = scalar (word i.seed (n + 1)) := by
  have eq := bound.native (2 * n + 1 + 2) (by omega)
  rw [show 12 + (2 * n + 1 + 2) = 15 + 2 * n by omega, lane,
    ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega] at eq
  exact eq

theorem unpack {bs : List Nat} (valid : ValidDigest bs) :
    (scalar (littleEndianValue (bs.take 31))).val < 2 ^ 248 ∧
    (scalar (bs[31]?.getD 0)).val < 256 ∧
    bs = littleEndian (scalar (littleEndianValue (bs.take 31))).val 31 ++
      [(scalar (bs[31]?.getD 0)).val] := by
  obtain ⟨low, high, bytes⟩ := ConfidentialTokenMintInputCompleteness.packed valid
  rw [scalar_no_wrap _ (Nat.lt_trans low (by decide)), scalar_no_wrap _ (Nat.lt_trans high (by decide))]
  exact ⟨low, high, bytes.symm⟩

theorem digest_preimage {bs : List Nat} (valid : ValidDigest bs) :
    preimage [.bytes32] [scalar (bs[31]?.getD 0), scalar (littleEndianValue (bs.take 31))] =
      some bs := by
  obtain ⟨lo, hi, bytes⟩ := unpack valid
  simp only [preimage, ite_eq_left (And.intro hi lo), Option.map_some, List.append_nil, ← bytes]

theorem Bound.low (bound : Bound i epochHash w) :
    w.native "%v12" = scalar (littleEndianValue (epochHash.take 31)) := bound.native 0 (by decide)

theorem Bound.high (bound : Bound i epochHash w) :
    w.native "%v13" = scalar (epochHash[31]?.getD 0) := bound.native 1 (by decide)

theorem Bound.seed (bound : Bound i epochHash w) :
    w.native "%v73" = scalar (littleEndianValue (i.seed.take 31)) := by
  have eq := odd_lane bound 29 (by decide)
  unfold word at eq
  rw [show 30 - (29 + 1) = 0 by decide, List.drop_zero] at eq
  exact eq

theorem epoch_preimage (bound : Bound i epochHash w) (valid : ValidDigest epochHash) :
    preimage [.bytes32] [w.native "%v13", w.native "%v12"] = some epochHash := by
  rw [bound.low, bound.high]
  exact digest_preimage valid

theorem seed_preimage (input : ConfidentialTokenMintInputCompleteness.Bound i amount w)
    (bound : Bound i epochHash w) (valid : ValidDigest i.seed) :
    preimage [.bytes32] [w.native "%input_$helper8_byte_31", w.native "%v73"] = some i.seed := by
  have high : w.native "%input_$helper8_byte_31" = scalar (i.seed[31]?.getD 0) :=
    byte_at input valid 31 (by decide)
  rw [high, bound.seed]
  exact digest_preimage valid

private theorem word_zero (seed : List Nat) (valid : ValidDigest seed) :
    word seed 0 = seed[30]?.getD 0 := by
  have len : (seed.take 31).length = 31 := by simp [valid.1]
  have index : 30 < (seed.take 31).length := by omega
  have whole : 30 < seed.length := by rw [valid.1]; decide
  rw [word, Nat.sub_zero, List.drop_eq_getElem_cons index,
    List.drop_eq_nil_of_le (by omega), List.getElem_take, List.getElem?_eq_getElem whole]
  simp [littleEndianValue]

private theorem word_succ (seed : List Nat) (valid : ValidDigest seed) (n : Nat) (hn : n < 30) :
    word seed (n + 1) = seed[29 - n]?.getD 0 + 256 * word seed n := by
  have len : (seed.take 31).length = 31 := by simp [valid.1]
  have index : 29 - n < (seed.take 31).length := by omega
  have whole : 29 - n < seed.length := by rw [valid.1]; omega
  rw [word, show 30 - (n + 1) = 29 - n by omega, List.drop_eq_getElem_cons index,
    List.getElem_take, littleEndianValue, show 29 - n + 1 = 30 - n by omega,
    List.getElem?_eq_getElem whole]
  rfl

private def previous : Nat → String
  | 0 => "%input_$helper8_byte_30"
  | j + 1 => s!"%v{15 + 2 * j}"

private theorem round_eq (n : Nat) : packingRound n =
    [.scalar (.mul (.immediate (scalar 256)) (.reference (previous n)) s!"%v{14 + 2 * n}"),
     .scalar (.add (.reference s!"%input_$helper8_byte_{29 - n}") (.reference s!"%v{14 + 2 * n}")
       s!"%v{15 + 2 * n}")] := by
  cases n <;> rfl

private theorem previous_eq (input : ConfidentialTokenMintInputCompleteness.Bound i amount w)
    (bound : Bound i epochHash w) (valid : ValidDigest i.seed) (n : Nat) (hn : n < 30) :
    w.native (previous n) = scalar (word i.seed n) := by
  cases n with
  | zero =>
    rw [word_zero i.seed valid]
    exact byte_at input valid 30 (by decide)
  | succ j => exact odd_lane bound j (by omega)

/-- All intermediate multiplication and addition constraints follow from
the byte recurrence. Field operations reduce modulo the native modulus. -/
theorem packing_holds (input : ConfidentialTokenMintInputCompleteness.Bound i amount w)
    (bound : Bound i epochHash w) (valid : ValidDigest i.seed) (ctx : EvalContext) (hash : Hash) :
    ∀ row ∈ packingRows, Holds ctx hash w row := by
  intro row h
  obtain ⟨n, index, h⟩ := List.mem_flatMap.mp h
  have hn := List.mem_range.mp index
  rw [round_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · simp only [Holds, Instruction.Holds, Operand.read, even_lane bound n hn,
      previous_eq input bound valid n hn, show (scalar 256).val = 256 by decide]
    apply Fin.ext
    exact (Nat.mul_mod_mod _ _ _).symm
  · simp only [Holds, Instruction.Holds, Operand.read, odd_lane bound n hn,
      even_lane bound n hn, byte_at input valid (29 - n) (by omega), word_succ i.seed valid n hn]
    apply Fin.ext
    exact Nat.add_mod _ _ _

theorem epoch_holds (input : ConfidentialTokenMintInputCompleteness.Bound i amount w)
    (bound : Bound i epochHash w) (width : i.epoch ≤ 2 ^ 64 - 1)
    (hashed : ctx.persistentHash32 (littleEndian i.epoch 32) = .ok epochHash)
    (valid : ValidDigest epochHash) (hash : Hash) :
    ∀ row ∈ epochRows, Holds ctx hash w row := by
  intro row h
  simp only [epochRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · have small := Nat.lt_of_le_of_lt width (show 2 ^ 64 - 1 < Field.modulus by decide)
    refine ⟨littleEndian i.epoch 32, ?_, ?_, ?_⟩
    · simp [preimage, Operand.read, input.epoch, scalar_no_wrap _ small]
    · rw [bound.digest]; exact hashed
    · rw [bound.digest]; exact valid
  · simp only [Holds, bound.low, bound.high, bound.digest]
    exact ⟨valid, unpack valid⟩

/-- The entire ordered region from epoch hashing through seed packing. -/
theorem rows_hold (input : ConfidentialTokenMintInputCompleteness.Bound i amount w)
    (bound : Bound i epochHash w)
    (bounds : ConfidentialTokenMintInputCompleteness.Bounds ctx i)
    (hashed : ctx.persistentHash32 (littleEndian i.epoch 32) = .ok epochHash)
    (valid : ValidDigest epochHash) (hash : Hash) :
    ∀ row ∈ epochRows ++ packingRows, Holds ctx hash w row := by
  intro row h
  rcases List.mem_append.mp h with h | h
  · exact epoch_holds input bound bounds.epoch hashed valid hash row h
  · exact packing_holds input bound bounds.seed ctx hash row h

end OpenZeppelinPort.ConfidentialTokenMintSeedCompleteness
