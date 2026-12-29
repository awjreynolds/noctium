import Noctium.Field

/-! Canonical BLS12-381 scalars and the operands that hold them. A reader outside this file refuses
a malformed encoding. -/

namespace Noctium.Verification.NativeRelation

abbrev Scalar := Fin Field.modulus

def scalar (n : Nat) : Scalar := ⟨n % Field.modulus, Nat.mod_lt _ (by decide)⟩
def zero : Scalar := ⟨0, by decide⟩
def one : Scalar := ⟨1, by decide⟩
def bit (b : _root_.Bool) : Scalar := if b then one else zero

theorem zero_ne_one : zero ≠ one := by decide

theorem bit_canonical (b : _root_.Bool) : (bit b).val = 0 ∨ (bit b).val = 1 := by
  cases b <;> simp [bit, zero, one]

abbrev Assignment := String → Scalar
abbrev Hash := List Scalar → Scalar

inductive Operand where
  | immediate (value : Scalar)
  | reference (name : String)
  deriving Repr, DecidableEq

def Operand.read (witness : Assignment) : Operand → Scalar
  | .immediate value => value
  | .reference name => witness name

end Noctium.Verification.NativeRelation
