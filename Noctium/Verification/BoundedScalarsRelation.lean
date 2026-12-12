import Noctium.Verification.NativeRelation

namespace Noctium.Verification.BoundedScalarsRelation

open NativeRelation

/-- The selected 3.2.1 ledger call after range and assertion elimination.
The byte decoder must match this entire program, including the output row. -/
def program : Program := {
  instructions := [
    .input .public "%input_expected",
    .bits (.reference "%input_expected") 9,
    .lessThan (.reference "%input_expected") (.immediate (scalar 511)) 9 "%v0",
    .assert (.reference "%v0"),
    .input .private "%input_left",
    .bits (.reference "%input_left") 8,
    .input .private "%input_right",
    .bits (.reference "%input_right") 8,
    .add (.reference "%input_left") (.reference "%input_right") "%v1",
    .bits (.reference "%v1") 9,
    .lessThan (.reference "%v1") (.immediate (scalar 511)) 9 "%v2",
    .assert (.reference "%v2"),
    .lessThan (.reference "%v1") (.immediate (scalar 511)) 9 "%v3",
    .assert (.reference "%v3"),
    .testEq (.reference "%v1") (.reference "%v1") "%v4",
    .assert (.reference "%v4"),
    .lessThan (.reference "%v1") (.immediate (scalar 511)) 9 "%v5",
    .assert (.reference "%v5"),
    .testEq (.reference "%v1") (.reference "%input_expected") "%v6",
    .assert (.reference "%v6"),
    .input .public "%input_old",
    .bits (.reference "%input_old") 9,
    .lessThan (.reference "%input_old") (.immediate (scalar 511)) 9 "%v7",
    .assert (.reference "%v7"),
    .testEq (.reference "%input_old") (.immediate zero) "%v8",
    .assert (.reference "%v8"),
    .impact (.immediate one) [.immediate (scalar 0x10), .immediate one, .immediate one,
      .immediate (scalar (Field.modulus - 2)), .reference "%input_expected"],
    .impact (.immediate one) [.immediate (scalar 0x0c), .immediate one,
      .immediate (scalar (Field.modulus - 2)), .reference "%input_expected"],
    .impact (.immediate one) [.immediate (scalar 0x30)],
    .impact (.immediate one) [.immediate (scalar 0x50), .immediate one,
      .immediate (scalar (Field.modulus - 2)), .immediate zero],
    .impact (.immediate one) [.immediate (scalar 0x0c), .immediate one,
      .immediate (scalar (Field.modulus - 2)), .reference "%input_old"],
    .impact (.immediate one) [.immediate (scalar 0x10), .immediate one, .immediate one,
      .immediate (scalar (Field.modulus - 2)), .immediate zero],
    .impact (.immediate one) [.immediate (scalar 0x11), .immediate one, .immediate one,
      .immediate (scalar (Field.modulus - 2)), .reference "%input_expected"],
    .impact (.immediate one) [.immediate (scalar 0x91)],
    .output []]
  outputArity := 0
  communicationsCommitment := true
}

def streams (expected left right total : Nat) : InputStreams :=
  ⟨[scalar expected, scalar total], [scalar left, scalar right]⟩

private def transcript (expected old : Scalar) : List (List Scalar) :=
  let field := scalar (Field.modulus - 2)
  [[scalar 0x10, one, one, field, expected],
   [scalar 0x0c, one, field, expected],
   [scalar 0x30],
   [scalar 0x50, one, field, zero],
   [scalar 0x0c, one, field, old],
   [scalar 0x10, one, one, field, zero],
   [scalar 0x11, one, one, field, expected],
   [scalar 0x91]]

/-- Preserve each VM operation boundary and its complete field encoding. -/
def groups (expected total : Nat) : List (List Scalar) :=
  transcript (scalar expected) (scalar total)

theorem no_returns (w : Assignment) : program.returns w = [] := by rfl

private theorem bounded_val {n : Nat} (h : n ≤ 510) : (scalar n).val = n :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide : 510 < Field.modulus))

private theorem checked_eq {a b out : Scalar}
    (test : out = bit (decide (a = b))) (asserted : out ≠ zero) : a = b := by
  by_cases equal : a = b
  · exact equal
  · simp [test, equal, bit] at asserted

/-- Every satisfying assignment binds the ordered inputs, the two asserted
equalities, and the exact public operations. No witness-generation premise. -/
theorem soundness (hash : Hash) (expected left right total : Nat)
    (w : Assignment) (publicGroups : List (List Scalar))
    (he : expected ≤ 510) (hl : left ≤ 255) (hr : right ≤ 255) (ht : total ≤ 510)
    (sat : CircuitSatisfies hash program (streams expected left right total) w publicGroups) :
    expected = left + right ∧ total = 0 ∧ publicGroups = groups expected total := by
  have pub := sat.publicInputs
  have priv := sat.privateInputs
  change [w "%input_expected", w "%input_old"] = [scalar expected, scalar total] at pub
  change [w "%input_left", w "%input_right"] = [scalar left, scalar right] at priv
  simp only [List.cons.injEq, and_true] at pub priv
  have add := sat.instructions _ (List.getElem_mem (l := program.instructions) (n := 8) (by decide))
  have sumTest := sat.instructions _ (List.getElem_mem (l := program.instructions) (n := 18) (by decide))
  have sumAssert := sat.instructions _ (List.getElem_mem (l := program.instructions) (n := 19) (by decide))
  have oldTest := sat.instructions _ (List.getElem_mem (l := program.instructions) (n := 24) (by decide))
  have oldAssert := sat.instructions _ (List.getElem_mem (l := program.instructions) (n := 25) (by decide))
  change w "%v1" = scalar ((w "%input_left").val + (w "%input_right").val) at add
  change w "%v6" = bit (decide (w "%v1" = w "%input_expected")) at sumTest
  change w "%v6" ≠ zero at sumAssert
  change w "%v8" = bit (decide (w "%input_old" = zero)) at oldTest
  change w "%v8" ≠ zero at oldAssert
  have sum := congrArg Fin.val (checked_eq sumTest sumAssert).symm
  rw [pub.1, add, priv.1, priv.2, bounded_val he, bounded_val (n := left) (by omega),
    bounded_val (n := right) (by omega), bounded_val (n := left + right) (by omega)] at sum
  have old := congrArg Fin.val (checked_eq oldTest oldAssert)
  rw [pub.2, bounded_val ht] at old
  refine ⟨sum, old, sat.groups.symm.trans ?_⟩
  change transcript (w "%input_expected") (w "%input_old") = _
  rw [pub.1, pub.2]
  rfl

private def witness (expected left right total : Nat) : Assignment
  | "%input_expected" => scalar expected
  | "%input_left" => scalar left
  | "%input_right" => scalar right
  | "%input_old" => scalar total
  | "%v1" => scalar (left + right)
  | _ => one

/-- Canonical bounded inputs satisfying both source equations supply a
witness for every row of the selected optimized call. -/
theorem completeness (hash : Hash) (expected left right total : Nat)
    (he : expected ≤ 510) (hl : left ≤ 255) (hr : right ≤ 255) (ht : total ≤ 510)
    (hsum : expected = left + right) (hzero : total = 0) :
    ∃ w, CircuitSatisfies hash program (streams expected left right total) w (groups expected total) := by
  refine ⟨witness expected left right total, ?_, rfl, rfl, rfl⟩
  subst total expected
  have lv := bounded_val (n := left) (by omega)
  have rv := bounded_val (n := right) (by omega)
  have sv := bounded_val he
  have limit : (scalar 511).val = 511 := rfl
  have z : scalar 0 = zero := rfl
  have less : left + right < 511 := by omega
  simp [program, Instruction.Holds, Operand.read, witness,
    lv, rv, sv, limit, z, less, bit, Ne.symm zero_ne_one, show zero.val = 0 from rfl] <;> omega

#print axioms soundness
#print axioms completeness
#print axioms no_returns

end Noctium.Verification.BoundedScalarsRelation
