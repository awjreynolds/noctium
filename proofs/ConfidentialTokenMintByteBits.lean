import Noctium.Verification.NativeRelation

namespace OpenZeppelinPort.ConfidentialTokenMintByteBits

def bits (n : Nat) : Nat → List _root_.Bool
  | 0 => []
  | k + 1 => decide (n % 2 = 1) :: bits (n / 2) k

private def littleEndian (n : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => n % 256 :: littleEndian (n / 256) k

private def expandByte (byte : Nat) : List _root_.Bool :=
  [1, 2, 4, 8, 16, 32, 64, 128].map fun mask => (byte &&& mask) != 0

/-- Read the low 32 bytes in little-endian order and visit each byte's
bits from its least significant bit to its most significant bit. -/
def byteBits (n : Nat) : List _root_.Bool :=
  (littleEndian n 32).flatMap expandByte

private theorem mask_bit (n i : Nat) : ((n &&& 2 ^ i) != 0) = n.testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne]
  constructor
  · intro nonzero
    obtain ⟨j, found⟩ := Nat.exists_testBit_of_ne_zero nonzero
    simp [Nat.testBit_two_pow] at found
    exact found.2.symm ▸ found.1
  · intro found eq
    have selected := congrArg (fun v : Nat => v.testBit i) eq
    simp [found] at selected

private theorem bits_range (n k : Nat) : bits n k = (List.range k).map n.testBit := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [bits, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def, Nat.testBit_zero,
      Nat.testBit_add_one]

private theorem expand_low_byte (n : Nat) : expandByte (n % 256) = bits n 8 := by
  rw [bits_range]
  change (List.range 8).map (fun i => ((n % 2 ^ 8) &&& 2 ^ i) != 0) = _
  apply List.map_congr_left
  intro i member
  rw [mask_bit, Nat.testBit_mod_two_pow, decide_eq_true (List.mem_range.mp member),
    Bool.true_and]

private theorem bits_split (n k rest : Nat) :
    bits n (k + rest) = bits n k ++ bits (n / 2 ^ k) rest := by
  induction k generalizing n with
  | zero => simp [bits]
  | succ k ih =>
    rw [Nat.succ_add, bits, ih, bits, List.cons_append, Nat.div_div_eq_div_mul,
      Nat.pow_succ']

private theorem expand_bytes (n k : Nat) :
    (littleEndian n k).flatMap expandByte = bits n (8 * k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [littleEndian, List.flatMap_cons, expand_low_byte, ih, Nat.mul_succ, Nat.add_comm,
      bits_split n 8]

/-- Byte masks and repeated division enumerate the same low 256 bits,
including leading zero bits and truncation of any higher bits. -/
theorem byteBits_eq (n : Nat) : byteBits n = bits n 256 :=
  expand_bytes n 32

end OpenZeppelinPort.ConfidentialTokenMintByteBits
