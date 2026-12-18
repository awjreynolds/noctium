import Noctium.Verification.NativeRelationJson

namespace Noctium.SDKPairWitnessRelation

open Lean Verification NativeRelation

private def ref (name : String) : Operand := .reference name
private def imm (n : Nat) : Operand := .immediate (scalar n)

/-- Independent instruction sequence for the optimized 3.2.1 PairWitness call.
The request and provider answer each have a private amount followed by a flag. -/
def program : Program := {
  instructions := [
    .input .public "%input_expected",
    .bits (ref "%input_expected") 8,
    .input .private "%input_request.amount",
    .input .private "%input_request.okay",
    .input .private "%input_$helper7",
    .input .private "%input_$helper8",
    .select (imm 1) (ref "%input_request.amount") (imm 0) "%v0",
    .bits (ref "%v0") 8,
    .testEq (ref "%v0") (ref "%v0") "%v1",
    .assert (ref "%v1"),
    .select (imm 1) (ref "%input_request.okay") (imm 0) "%v2",
    .bits (ref "%v2") 1,
    .testEq (ref "%v2") (ref "%v2") "%v3",
    .assert (ref "%v3"),
    .select (imm 1) (ref "%input_$helper7") (imm 0) "%v4",
    .bits (ref "%v4") 8,
    .testEq (ref "%v4") (ref "%v4") "%v5",
    .assert (ref "%v5"),
    .select (imm 1) (ref "%input_$helper8") (imm 0) "%v6",
    .bits (ref "%v6") 1,
    .testEq (ref "%v6") (ref "%v6") "%v7",
    .assert (ref "%v7"),
    .bits (ref "%input_$helper7") 8,
    .testEq (ref "%input_$helper7") (ref "%input_expected") "%v8",
    .testEq (ref "%v8") (imm 1) "%v9",
    .assert (ref "%v9"),
    .testEq (ref "%input_$helper8") (imm 0) "%v10",
    .not (ref "%v10") "%v11",
    .testEq (ref "%v11") (imm 1) "%v12",
    .assert (ref "%v12"),
    .impact (imm 1) [imm 16, imm 1, imm 1, imm (Field.modulus - 2), ref "%input_expected"],
    .impact (imm 1) [imm 12, imm 1, imm (Field.modulus - 2), ref "%input_expected"],
    .impact (imm 1) [imm 16, imm 1, imm 1, imm (Field.modulus - 2), imm 0],
    .impact (imm 1) [imm 17, imm 1, imm 1, imm (Field.modulus - 2), ref "%input_$helper7"],
    .impact (imm 1) [imm 145],
    .output []]
  outputArity := 0
  communicationsCommitment := true
}

def groups (expected : Scalar) : List (List Scalar) :=
  let marker := scalar (Field.modulus - 2)
  [[scalar 16, one, one, marker, expected],
   [scalar 12, one, marker, expected],
   [scalar 16, one, one, marker, zero],
   [scalar 17, one, one, marker, expected],
   [scalar 145]]

def checked (call : Json) : Bool :=
  match NativeRelationJson.decode call with
  | .ok decoded => decide (decoded = program)
  | .error _ => false

theorem decode_checked {call : Json} (ok : checked call = true) :
    NativeRelationJson.decode call = .ok program := by
  cases decoded : NativeRelationJson.decode call with
  | error reason => simp [checked, decoded] at ok
  | ok p =>
    have eq : p = program := by simpa [checked, decoded] using ok
    rw [eq]

private theorem selected_bound {hash : Hash} {w : Assignment} {src dst : String} {width : Nat}
    (selected : Instruction.Holds hash w (.select (imm 1) (ref src) (imm 0) dst))
    (bounded : Instruction.Holds hash w (.bits (ref dst) width)) :
    (w src).val < 2 ^ width := by
  have eq : w dst = w src := selected.2.trans (ite_eq_left (by rfl))
  change (w dst).val < 2 ^ width at bounded
  rwa [eq] at bounded

/-- The assignment is arbitrary. Infer the complete private stream shape,
the request ranges, both reply fields and the entire public transcript. -/
theorem sound {hash : Hash} {x : Scalar} {inputs : List Scalar} {w : Assignment}
    {view : List (List Scalar)} (sat : CircuitSatisfies hash program ⟨[x], inputs⟩ w view) :
    x.val < 256 ∧ (∃ a b : Scalar, a.val < 256 ∧ b.val < 2 ∧ inputs = [a, b, x, one]) ∧
    view = groups x ∧ program.returns w = [] ∧ program.skips w = List.replicate 5 none := by
  have row (n : Nat) (h : n < program.instructions.length) :=
    sat.instructions _ (List.getElem_mem (l := program.instructions) (n := n) h)
  have exp : w "%input_expected" = x :=
    (List.cons.inj (show [w "%input_expected"] = [x] from sat.publicInputs)).1
  have amount : (w "%input_request.amount").val < 256 :=
    selected_bound (hash := hash) (w := w) (src := "%input_request.amount") (dst := "%v0")
      (width := 8) (row 6 (by decide)) (row 7 (by decide))
  have flag : (w "%input_request.okay").val < 2 :=
    selected_bound (hash := hash) (w := w) (src := "%input_request.okay") (dst := "%v2")
      (width := 1) (row 10 (by decide)) (row 11 (by decide))
  have answerBit : (w "%input_$helper8").val < 2 :=
    selected_bound (hash := hash) (w := w) (src := "%input_$helper8") (dst := "%v6")
      (width := 1) (row 18 (by decide)) (row 19 (by decide))
  have v8 : w "%v8" = one := test_eq_assert_sound _ _ (w "%v9")
    (row 24 (by decide)) (row 25 (by decide))
  have answer : w "%input_$helper7" = w "%input_expected" :=
    test_eq_assert_sound _ _ (w "%v8") (row 23 (by decide)) (v8 ▸ Ne.symm zero_ne_one)
  have v11 : w "%v11" = one := test_eq_assert_sound _ _ (w "%v12")
    (row 28 (by decide)) (row 29 (by decide))
  have truth : w "%input_$helper8" = one := by
    have nz : w "%input_$helper8" ≠ zero := by
      intro eq
      have zeroTest : w "%v10" = bit (decide (w "%input_$helper8" = zero)) := row 26 (by decide)
      have negated : w "%v11" = if w "%v10" = zero then one else zero := (row 27 (by decide)).2
      simp [eq, bit, zeroTest, v11, Ne.symm zero_ne_one] at negated
    have ne : (w "%input_$helper8").val ≠ 0 := fun h => nz (Fin.ext h)
    exact Fin.ext (show (w "%input_$helper8").val = 1 by omega)
  refine ⟨exp ▸ (show (w "%input_expected").val < 256 from row 1 (by decide)),
    ⟨_, _, amount, flag, ?_⟩, ?_, rfl, rfl⟩
  · have order : inputs = [w "%input_request.amount", w "%input_request.okay",
        w "%input_$helper7", w "%input_$helper8"] := sat.privateInputs.symm
    rwa [truth, answer, exp] at order
  · rw [← sat.groups]
    simp [Program.groups, program, groups, ref, imm, Operand.read, answer, exp,
      show scalar 1 = one by rfl, show scalar 0 = zero by rfl]

private def witness (x amount flag : Scalar) : Assignment := fun name =>
  if name == "%input_expected" || name == "%input_$helper7" || name == "%v4" then x
  else if name == "%input_request.amount" || name == "%v0" then amount
  else if name == "%input_request.okay" || name == "%v2" then flag
  else if name == "%v10" then zero
  else one

theorem complete (hash : Hash) (x amount flag : Scalar)
    (hx : x.val < 256) (ha : amount.val < 256) (hb : flag.val < 2) :
    ∃ w, CircuitSatisfies hash program ⟨[x], [amount, flag, x, one]⟩ w (groups x) := by
  refine ⟨witness x amount flag, ?_, rfl, rfl, rfl⟩
  simp [program, Instruction.Holds, Operand.read, witness, ref, imm, hx, ha, hb, bit,
    show scalar 1 = one by rfl, show scalar 0 = zero by rfl, Ne.symm zero_ne_one,
    show one.val < 2 by decide]

end Noctium.SDKPairWitnessRelation
