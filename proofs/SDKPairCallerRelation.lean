import Noctium.Verification.NativeRelationJson

namespace Noctium.SDKPairCallerRelation

open Lean Verification NativeRelation

private def imm (n : Nat) := Operand.immediate (scalar n)
private def ref := Operand.reference
private def emit := Instruction.impact (.immediate one)
private def wire (i : Nat) := "%v" ++ toString i

/-- The selector for claim ends in bytes [0, 215, 138]. The high byte 138
appears directly in the claim. The low limb starts with 215 * 256 because
the next byte is zero and the producer removes that addition. -/
private def remaining : List Nat :=
  [42, 248, 221, 176, 95, 27, 220, 61, 137, 250, 200, 165, 105, 107, 66,
   171, 162, 93, 166, 37, 182, 92, 139, 149, 43, 129, 168, 216, 16]

private def steps (i : Nat) : List Nat → List Instruction
  | [] => []
  | b :: bs =>
    .mul (imm 256) (ref (wire i)) (wire (i+1)) ::
    .add (imm b) (ref (wire (i+1))) (wire (i+2)) ::
    steps (i+2) bs

private def pack (v : Scalar) : List Nat → Scalar
  | [] => v
  | b :: bs => pack (scalar ((scalar b).val + (scalar (256 * v.val)).val)) bs

def selectorLow := pack (scalar (256 * 215)) remaining

def selectorBytes : List Nat := remaining.reverse ++ [0, 215, 138]

theorem selector_exact :
    selectorLow.val = NativeRelationJson.littleEndianValue (selectorBytes.take 31) ∧
    selectorBytes[31]? = some 138 := by decide +kernel

private def selector : List Instruction :=
  .mul (imm 256) (imm 215) (wire 0) :: steps 0 remaining

private def guardRows : List Instruction := [
  .input .private "%input_opening",
  .input .private "%input_requestAmount",
  .bits (ref "%input_requestAmount") 8,
  .input .private "%input_requestOkay",
  .boolean (ref "%input_requestOkay"),
  .input .private "%input_expected",
  .bits (ref "%input_expected") 8,
  .input .public "%input__noctium_bytes_target_0",
  .bits (ref "%input__noctium_bytes_target_0") 8,
  .input .public "%input__noctium_bytes_target_1",
  .bits (ref "%input__noctium_bytes_target_1") 248]

private def route : List Instruction := [
  emit [imm 48],
  emit [imm 80, imm 1, imm (Field.modulus - 2), imm 0],
  emit [imm 12, imm 1, imm 32, ref "%input__noctium_bytes_target_0", ref "%input__noctium_bytes_target_1"],
  emit [imm 64],
  emit [imm 128, imm 1, imm 1, imm 3],
  emit [imm 48],
  emit [imm 4]]

private def digest := Instruction.hash
  [ref "%input_opening", ref "%input_requestAmount", ref "%input_requestOkay", ref "%input_expected"] "%v59"

private def claim : List Instruction := [
  emit [imm 16, imm 1, imm 3, imm 32, imm 32, imm (Field.modulus - 2),
        ref "%input__noctium_bytes_target_0", ref "%input__noctium_bytes_target_1",
        imm 138, ref "%v58", ref "%v59"],
  emit [imm 23, imm 160],
  emit [imm 16, imm 0],
  emit [imm 162],
  emit [imm 64],
  .output []]

def program : Program :=
  ⟨guardRows ++ route ++ selector ++ [digest] ++ claim, 0, Bool.true⟩

def checked (raw : Json) : Bool :=
  match NativeRelationJson.decode raw with
  | .ok decoded => decide (decoded = program)
  | .error _ => false

theorem decode_checked {raw : Json} (ok : checked raw = true) :
    NativeRelationJson.decode raw = .ok program := by
  cases decoded : NativeRelationJson.decode raw with
  | error reason => simp [checked, decoded] at ok
  | ok p =>
    have eq : p = program := by simpa [checked, decoded] using ok
    rw [eq]

def groups (hi lo commitment : Scalar) : List (List Scalar) :=
  let marker := scalar (Field.modulus - 2)
  [[scalar 48], [scalar 80, one, marker, zero],
   [scalar 12, one, scalar 32, hi, lo], [scalar 64], [scalar 128, one, one, scalar 3],
   [scalar 48], [scalar 4],
   [scalar 16, one, scalar 3, scalar 32, scalar 32, marker, hi, lo, scalar 138,
    selectorLow, commitment],
   [scalar 23, scalar 160], [scalar 16, zero], [scalar 162], [scalar 64]]

theorem dimensions (w : Assignment) :
    program.instructions.length = 84 ∧ program.skips w = List.replicate 12 none ∧
    program.returns w = [] ∧ program.communicationsCommitment = Bool.true :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem steps_sound (hash : Hash) (w : Assignment) (i : Nat)
    (bytes : List Nat) (ok : ∀ op ∈ steps i bytes, op.Holds hash w) :
    w (wire (i + 2 * bytes.length)) = pack (w (wire i)) bytes := by
  induction bytes generalizing i with
  | nil => simp [pack]
  | cons b bs ih =>
    simp only [steps, List.forall_mem_cons] at ok
    obtain ⟨mul, add, rest⟩ := ok
    change w (wire (i+1)) = scalar (256 * (w (wire i)).val) at mul
    change w (wire (i+2)) = scalar ((scalar b).val + (w (wire (i+1))).val) at add
    rw [mul] at add
    rw [show i + 2 * (b :: bs).length = i + 2 + 2 * bs.length by simp; omega,
      ih (i+2) rest, add, pack]

private theorem selector_sound (hash : Hash) (w : Assignment)
    (ok : ∀ op ∈ selector, op.Holds hash w) : w "%v58" = selectorLow := by
  simp only [selector, List.forall_mem_cons] at ok
  have base : w (wire 0) = scalar (256 * 215) := ok.1
  have result := steps_sound hash w 0 remaining ok.2
  rw [base] at result
  exact result

def streams (opening amount flag expected hi lo : Scalar) : InputStreams :=
  ⟨[hi, lo], [opening, amount, flag, expected]⟩

def Valid (amount flag expected hi lo : Scalar) : Prop :=
  amount.val < 256 ∧ (flag = zero ∨ flag = one) ∧ expected.val < 256 ∧
  hi.val < 256 ∧ lo.val < 2 ^ 248

/-- Recover the public route, ordered hash input and fixed operation selector
from any satisfying assignment, without assuming injectivity of the hash. -/
theorem sound {hash : Hash} {opening amount flag expected hi lo : Scalar}
    {w : Assignment} {view : List (List Scalar)}
    (sat : CircuitSatisfies hash program (streams opening amount flag expected hi lo) w view) :
    Valid amount flag expected hi lo ∧ view = groups hi lo (hash [opening, amount, flag, expected]) := by
  have priv : [w "%input_opening", w "%input_requestAmount", w "%input_requestOkay",
      w "%input_expected"] = [opening, amount, flag, expected] := sat.privateInputs
  have pub : [w "%input__noctium_bytes_target_0", w "%input__noctium_bytes_target_1"] =
      [hi, lo] := sat.publicInputs
  simp only [List.cons.injEq, and_true] at priv pub
  obtain ⟨hop, ha, hb, he⟩ := priv
  obtain ⟨hhi, hlo⟩ := pub
  have rows := sat.instructions
  simp only [program, List.forall_mem_append, List.forall_mem_singleton] at rows
  obtain ⟨⟨⟨⟨guards, _⟩, sel⟩, hashed⟩, _⟩ := rows
  have selectorAt := selector_sound hash w sel
  have hashAt : w "%v59" = hash [w "%input_opening", w "%input_requestAmount",
      w "%input_requestOkay", w "%input_expected"] := hashed
  constructor
  · simpa [Valid, guardRows, Instruction.Holds, ref, Operand.read, ha, hb, he, hhi, hlo] using guards
  · rw [← sat.groups]
    simp [Program.groups, program, guardRows, route, selector, steps, remaining, digest, claim,
      emit, imm, ref, groups, Operand.read, selectorAt, hashAt, hop, ha, hb, he, hhi, hlo,
      show scalar 1 = one by rfl, show scalar 0 = zero by rfl]

private def values (v : Scalar) : List Nat → List Scalar
  | [] => []
  | b :: bs =>
    let product := scalar (256 * v.val)
    let sum := scalar ((scalar b).val + product.val)
    product :: sum :: values sum bs

private def selectorWires (name : String) : Scalar :=
  let base := scalar (256 * 215)
  let index := (List.range 59).findIdx (fun i => wire i == name)
  (base :: values base remaining)[index]?.getD zero

private def assignment (hash : Hash) (opening amount flag expected hi lo : Scalar) : Assignment
  | "%input_opening" => opening
  | "%input_requestAmount" => amount
  | "%input_requestOkay" => flag
  | "%input_expected" => expected
  | "%input__noctium_bytes_target_0" => hi
  | "%input__noctium_bytes_target_1" => lo
  | "%v59" => hash [opening, amount, flag, expected]
  | name => selectorWires name

private theorem selector_ok (hash : Hash) (opening amount flag expected hi lo : Scalar) :
    ∀ op ∈ selector, op.Holds hash (assignment hash opening amount flag expected hi lo) := by
  simp only [selector, steps, remaining, Nat.reduceAdd, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals simp only [Instruction.Holds, Operand.read, imm, ref]
  all_goals apply Fin.ext
  all_goals rfl

theorem complete (hash : Hash) (opening amount flag expected hi lo : Scalar)
    (valid : Valid amount flag expected hi lo) :
    ∃ w, CircuitSatisfies hash program (streams opening amount flag expected hi lo) w
      (groups hi lo (hash [opening, amount, flag, expected])) := by
  let w := assignment hash opening amount flag expected hi lo
  have sat : CircuitSatisfies hash program (streams opening amount flag expected hi lo)
      w (program.groups w) := by
    refine ⟨?_, rfl, rfl, rfl⟩
    simp only [program, List.forall_mem_append, List.forall_mem_singleton]
    refine ⟨⟨⟨⟨?_, ?_⟩, selector_ok hash opening amount flag expected hi lo⟩, ?_⟩, ?_⟩
    · simpa [Valid, guardRows, Instruction.Holds, Operand.read, ref, w, assignment] using valid
    · simp [route, emit, Instruction.Holds, Operand.read]
    · rfl
    · simp [claim, emit, Instruction.Holds, Operand.read]
  rw [← (sound sat).2]
  exact ⟨w, sat⟩

theorem satisfies_iff (hash : Hash) (opening amount flag expected hi lo : Scalar)
    (view : List (List Scalar)) :
    (∃ w, CircuitSatisfies hash program (streams opening amount flag expected hi lo) w view) ↔
    Valid amount flag expected hi lo ∧ view = groups hi lo (hash [opening, amount, flag, expected]) := by
  constructor
  · rintro ⟨w, sat⟩
    exact sound sat
  · rintro ⟨valid, rfl⟩
    exact complete hash opening amount flag expected hi lo valid

/-- Both tape lengths and their order follow from the decoded instructions.
The only public reads are the two limbs of the same Bytes32 address. -/
theorem accepted_iff (hash : Hash) (inputs : InputStreams) (view : List (List Scalar)) :
    (∃ w, CircuitSatisfies hash program inputs w view) ↔
    ∃ opening amount flag expected hi lo : Scalar,
      inputs = streams opening amount flag expected hi lo ∧ Valid amount flag expected hi lo ∧
      view = groups hi lo (hash [opening, amount, flag, expected]) := by
  constructor
  · rintro ⟨w, sat⟩
    have order : inputs = streams (w "%input_opening") (w "%input_requestAmount")
        (w "%input_requestOkay") (w "%input_expected")
        (w "%input__noctium_bytes_target_0") (w "%input__noctium_bytes_target_1") := by
      cases inputs
      apply InputStreams.mk.injEq _ _ _ _ |>.mpr
      exact ⟨sat.publicInputs.symm, sat.privateInputs.symm⟩
    rw [order] at sat
    exact ⟨_, _, _, _, _, _, order, sound sat⟩
  · rintro ⟨opening, amount, flag, expected, hi, lo, rfl, valid, rfl⟩
    exact complete hash opening amount flag expected hi lo valid

end Noctium.SDKPairCallerRelation
