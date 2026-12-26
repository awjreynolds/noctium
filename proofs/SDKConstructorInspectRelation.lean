import Noctium.Verification.NativeRelationJson

namespace Noctium.SDKConstructorInspectRelation

open Lean Verification NativeRelation

private def ref (name : String) : Operand := .reference name
private def imm (n : Nat) : Operand := .immediate (scalar n)
private def marker : Operand := imm (Field.modulus - 2)

/-- The inspect call has no argument header or private inputs. Its public
stream contains the permission and two independently supplied state reads. -/
def program : Program := {
  instructions := [
    .input .public "%input_allowCall",
    .boolean (ref "%input_allowCall"),
    .testEq (ref "%input_allowCall") (imm 1) "%v0",
    .assert (ref "%v0"),
    .input .public "%input_observedAmount",
    .bits (ref "%input_observedAmount") 16,
    .input .public "%input_wasSpent",
    .boolean (ref "%input_wasSpent"),
    .testEq (ref "%input_wasSpent") (imm 0) "%v1",
    .assert (ref "%v1"),
    .impact (imm 1) [imm 16, imm 1, imm 1, marker, ref "%input_allowCall"],
    .impact (imm 1) [imm 12, imm 1, marker, ref "%input_allowCall"],
    .impact (imm 1) [imm 48],
    .impact (imm 1) [imm 80, imm 1, imm 1, imm 0],
    .impact (imm 1) [imm 12, imm 1, imm 2, ref "%input_observedAmount"],
    .impact (imm 1) [imm 48],
    .impact (imm 1) [imm 80, imm 1, imm 1, imm 1],
    .impact (imm 1) [imm 12, imm 1, imm 1, ref "%input_wasSpent"],
    .impact (imm 1) [imm 16, imm 1, imm 1, imm 1, imm 1],
    .select (imm 1) (imm 1) (imm 0) "%v2",
    .impact (imm 1) [imm 17, imm 1, imm 1, imm 1, ref "%v2"],
    .impact (imm 1) [imm 145],
    .output [ref "%input_observedAmount"]]
  outputArity := 1
  communicationsCommitment := true
}

def groups (value : Scalar) : List (List Scalar) :=
  let m := scalar (Field.modulus - 2)
  [[scalar 16, one, one, m, one], [scalar 12, one, m, one],
   [scalar 48], [scalar 80, one, one, zero], [scalar 12, one, scalar 2, value],
   [scalar 48], [scalar 80, one, one, one], [scalar 12, one, one, zero],
   [scalar 16, one, one, one, one], [scalar 17, one, one, one, one], [scalar 145]]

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

theorem sound {hash : Hash} {permission value spent : Scalar} {hidden : List Scalar}
    {w : Assignment} {view : List (List Scalar)}
    (sat : CircuitSatisfies hash program ⟨[permission, value, spent], hidden⟩ w view) :
    permission = one ∧ value.val < 65536 ∧ spent = zero ∧ hidden = [] ∧
    view = groups value ∧ program.returns w = [value] ∧ program.skips w = List.replicate 11 none := by
  have row (n : Nat) (h : n < program.instructions.length) :=
    sat.instructions _ (List.getElem_mem (l := program.instructions) (n := n) h)
  have order : [w "%input_allowCall", w "%input_observedAmount", w "%input_wasSpent"] =
      [permission, value, spent] := sat.publicInputs
  simp only [List.cons.injEq, and_true] at order
  obtain ⟨rfl, rfl, rfl⟩ := order
  have allow : w "%input_allowCall" = one := test_eq_assert_sound _ _ (w "%v0")
    (row 2 (by decide)) (row 3 (by decide))
  have unspent : w "%input_wasSpent" = zero := test_eq_assert_sound _ _ (w "%v1")
    (row 8 (by decide)) (row 9 (by decide))
  have write : w "%v2" = one := (row 19 (by decide)).2.trans (ite_eq_left (by rfl))
  refine ⟨allow, row 5 (by decide), unspent, sat.privateInputs.symm, ?_, rfl, rfl⟩
  rw [← sat.groups]
  simp [Program.groups, program, groups, ref, imm, marker, Operand.read, allow, unspent, write,
    show scalar 1 = one by rfl, show scalar 0 = zero by rfl]

private def witness (value : Scalar) : Assignment := fun name =>
  if name == "%input_observedAmount" then value
  else if name == "%input_wasSpent" then zero else one

theorem complete (hash : Hash) (value : Scalar) (bound : value.val < 65536) :
    ∃ w, CircuitSatisfies hash program ⟨[one, value, zero], []⟩ w (groups value) := by
  refine ⟨witness value, ?_, rfl, rfl, rfl⟩
  simp [program, Instruction.Holds, Operand.read, witness, ref, imm, bound, bit,
    show scalar 1 = one by rfl, show scalar 0 = zero by rfl, Ne.symm zero_ne_one]

end Noctium.SDKConstructorInspectRelation
