import proofs.ConfidentialTokenMintRustBits
import proofs.ConfidentialTokenMintNativeMemo

/-! Native-to-Jubjub and the one-output Encode branch, midnight-zkir
7a51b33. The model interprets the two 256-bit digits of from_bytes_wide
as integers. It assumes the field library implements modular reduction,
without verifying Montgomery multiplication or the Rust compiler. -/

namespace OpenZeppelinPort.ConfidentialTokenMintJubjubConversion

open Noctium Noctium.Verification NativeRelation
open NativeRelationJson (littleEndianValue)
open ConfidentialTokenMintNativeMeaning (littleEndian)
open ConfidentialTokenMintNativeMemo (pack_le)
open ConfidentialTokenMintByteBits (bits)
open ConfidentialTokenMintRustBits (fromBits reconstruct)

private theorem append_value (xs ys : List Nat) :
    littleEndianValue (xs ++ ys) =
      littleEndianValue xs + 256 ^ xs.length * littleEndianValue ys := by
  induction xs with
  | nil => simp [littleEndianValue]
  | cons x xs ih =>
    simp only [List.cons_append, littleEndianValue, ih, List.length_cons, Nat.pow_succ',
      Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- Pack consecutive eight-byte little-endian limbs, low limb first. -/
def readLimbs : Nat → List Nat → Nat
  | 0, _ => 0
  | k + 1, bytes =>
    littleEndianValue (bytes.take 8) + 2 ^ 64 * readLimbs k (bytes.drop 8)

theorem readLimbs_exact (k : Nat) (bytes : List Nat) (size : bytes.length = 8 * k) :
    readLimbs k bytes = littleEndianValue bytes := by
  induction k generalizing bytes with
  | zero =>
    have empty : bytes = [] := by simpa using size
    subst bytes
    rfl
  | succ k ih =>
    have first : (bytes.take 8).length = 8 := by rw [List.length_take]; omega
    have rest : (bytes.drop 8).length = 8 * k := by rw [List.length_drop]; omega
    have split := append_value (bytes.take 8) (bytes.drop 8)
    rw [List.take_append_drop, first] at split
    rw [readLimbs, ih _ rest]
    exact split.symm

def wideValue (bytes : List Nat) : Nat :=
  readLimbs 4 (bytes.take 32) + 2 ^ 256 * readLimbs 4 (bytes.drop 32)

def padded (v : Scalar) := littleEndian v.val 32 ++ List.replicate 32 0

theorem padded_value (v : Scalar) : wideValue (padded v) = v.val := by
  obtain ⟨value, len⟩ := pack_le v.val 32 (Nat.lt_trans v.isLt (by decide))
  have take : (padded v).take 32 = littleEndian v.val 32 := by
    exact len ▸ List.take_left (l₁ := littleEndian v.val 32) (l₂ := List.replicate 32 0)
  have drop : (padded v).drop 32 = List.replicate 32 0 := by
    exact len ▸ List.drop_left (l₁ := littleEndian v.val 32) (l₂ := List.replicate 32 0)
  rw [wideValue, take, drop, readLimbs_exact _ _ len, value]
  rfl

def reduceNative (v : Scalar) : Fin Jubjub.scalarOrder :=
  ⟨wideValue (padded v) % Jubjub.scalarOrder, Nat.mod_lt _ (by decide)⟩

theorem reduce_exact (v : Scalar) :
    reduceNative v = ⟨v.val % Jubjub.scalarOrder, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext
  exact congrArg (· % Jubjub.scalarOrder) (padded_value v)

/-- The subgroup uses 252 bits. The target packs up to 254 bits per
public field. Reject a second chunk in the single-output mint decoder. -/
def encodeOne (k : Fin Jubjub.scalarOrder) : Option Scalar :=
  let values := bits k.val 252
  if (values.drop 254).isEmpty then some (fromBits (values.take 254)) else none

private theorem bits_length (n width : Nat) : (bits n width).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih => simp [bits, ih]

theorem encode_exact (k : Fin Jubjub.scalarOrder) :
    encodeOne k = some (scalar k.val) := by
  have len : (bits k.val 252).length ≤ 254 := by rw [bits_length]; decide
  have small : k.val < Field.modulus := Nat.lt_trans k.isLt (by decide)
  rw [encodeOne, List.drop_eq_nil_of_le len, List.take_of_length_le len]
  change some (fromBits (bits k.val 252)) = _
  apply congrArg some
  apply Fin.ext
  rw [reconstruct _ _ (Nat.lt_trans k.isLt (by decide)) small]
  exact (Nat.mod_eq_of_lt small).symm

theorem round_trip (v : Scalar) :
    encodeOne (reduceNative v) = some v ↔ v.val < Jubjub.scalarOrder := by
  rw [encode_exact, Option.some.injEq, Fin.ext_iff, reduce_exact]
  have small : v.val % Jubjub.scalarOrder < Jubjub.scalarOrder :=
    Nat.mod_lt _ (by decide)
  change v.val % Jubjub.scalarOrder % Field.modulus = v.val ↔ _
  rw [Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))]
  exact ⟨fun h => h ▸ small, Nat.mod_eq_of_lt⟩

open ConfidentialTokenMintNativeMeaning (Satisfies Witness)
open ConfidentialTokenMintRelation (MintProgram Row decode)

/-- In the checked mint circuit the scalar used by the amount generator
retains the complete native input. Its bound comes from the supply rows. -/
theorem mint_amount_exact {bytes : ArtifactBytes.Bytes} {ctx : EvalContext}
    {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}
    (checked : ConfidentialTokenMintNativeCredit.check bytes = _root_.Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    (w.exponent "%v9").val = (w.native "%input_value").val ∧
    encodeOne (w.exponent "%v9") = some (w.native "%input_value") := by
  have bound := (ConfidentialTokenMintNativeCredit.checked_mint_credit checked decoded sat).1
  have small := Nat.lt_of_le_of_lt bound
    (show ConfidentialTokenMintSupply.uint128Max < Jubjub.scalarOrder by decide)
  obtain ⟨_, actual, parsed, _, prior, _⟩ := ConfidentialTokenMintNativeCredit.check_sound checked
  rw [decoded] at parsed
  cases Except.ok.inj parsed
  have found : Row.scalarFromNative (.reference "%input_value") "%v9" ∈
      (p.rows.drop 79).take 10 := by rw [prior]; decide
  have converted : (w.exponent "%v9").val =
      (w.native "%input_value").val % Jubjub.scalarOrder :=
    sat.constraints _ (List.mem_of_mem_drop (List.mem_of_mem_take found))
  have same : w.exponent "%v9" = reduceNative (w.native "%input_value") := by
    rw [reduce_exact]
    exact Fin.ext converted
  exact ⟨converted.trans (Nat.mod_eq_of_lt small), by rw [same]; exact (round_trip _).mpr small⟩

end OpenZeppelinPort.ConfidentialTokenMintJubjubConversion
