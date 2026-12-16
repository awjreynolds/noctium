import proofs.ConfidentialTokenMintByteBits

/-! Field-bit operations in midnight-zkir 7a51b33, zkir/src/ir_vm.rs
lines 313–344 and 529–537. Canonical field values use 32 little-endian
bytes. The upper bound on a ZKIR width is strict. -/

namespace OpenZeppelinPort.ConfidentialTokenMintRustBits

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintByteBits

private theorem all_clear (n size : Nat) (fits : n < 2 ^ size) :
    (bits n size).any id = false ↔ n = 0 := by
  induction size generalizing n with
  | zero => simp [bits]; omega
  | succ size ih =>
    rw [Nat.pow_succ] at fits
    simp [bits, ih (n / 2) (by omega)]
    omega

theorem high_clear (n size width : Nat) (fits : n < 2 ^ size) (bound : width ≤ size) :
    ((bits n size).drop width).any id = false ↔ n < 2 ^ width := by
  induction width generalizing n size with
  | zero => simp [all_clear n size fits]
  | succ width ih =>
    cases size with
    | zero => omega
    | succ size =>
      rw [Nat.pow_succ] at fits
      rw [bits, List.drop_succ_cons, ih _ _ (by omega) (by omega), Nat.pow_succ]
      omega

private theorem take_bits (n width size : Nat) (bound : width ≤ size) :
    (bits n size).take width = bits n width := by
  induction width generalizing n size with
  | zero => simp [bits]
  | succ width ih =>
    cases size with
    | zero => omega
    | succ size => simp [bits, ih _ size (by omega)]

def fromBits (values : List _root_.Bool) : Scalar :=
  values.reverse.foldl (fun acc b => scalar (acc.val * 2 + b.toNat)) zero

theorem reconstruct (n width : Nat) (fits : n < 2 ^ width) (canonical : n < Field.modulus) :
    (fromBits (bits n width)).val = n := by
  induction width generalizing n with
  | zero => simp [fromBits, bits, zero]; omega
  | succ width ih =>
    rw [Nat.pow_succ] at fits
    have lower := ih (n / 2) (by omega) (by omega)
    rw [bits, fromBits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold fromBits at lower
    rw [lower]
    have eq : n / 2 * 2 + (decide (n % 2 = 1)).toNat = n := by
      by_cases h : n % 2 = 1 <;> simp [h] <;> omega
    simp [eq, scalar, Nat.mod_eq_of_lt canonical]

def resolveBits (v : Scalar) (width : Nat) : Option (List _root_.Bool) :=
  let values := byteBits v.val
  if width ≥ 255 then none
  else if (values.drop width).any id then none
  else some (values.take width)

theorem resolve_exact (v : Scalar) (width : Nat) (bound : width < 255) :
    resolveBits v width = if v.val < 2 ^ width then some (bits v.val width) else none := by
  have fits : v.val < 2 ^ 256 := Nat.lt_trans v.isLt (by decide)
  have size : width ≤ 256 := by omega
  rw [resolveBits, byteBits_eq, ite_eq_right (by omega), take_bits _ _ _ size]
  have clear := high_clear v.val 256 width fits size
  cases h : ((bits v.val 256).drop width).any id <;> simp [h] at clear ⊢ <;> simp [clear]

theorem rebuild_exact (v : Scalar) (width : Nat) (bound : width < 255) :
    (resolveBits v width).map fromBits = if v.val < 2 ^ width then some v else none := by
  rw [resolve_exact v width bound]
  split
  · rename_i h
    exact congrArg some (Fin.ext (reconstruct _ _ h v.isLt))
  · rfl

end OpenZeppelinPort.ConfidentialTokenMintRustBits
