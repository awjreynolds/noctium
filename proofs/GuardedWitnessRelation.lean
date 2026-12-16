import Noctium.Verification.NativeRelationJson

namespace Noctium.GuardedWitnessRelation

open Verification NativeRelation

private def r (name : String) := Operand.reference name
private def c (n : Nat) := Operand.immediate (scalar n)
private def z := Operand.immediate zero
private def u := Operand.immediate one
private def expected := r "%input_expected"
private def flag := r "%input_$helper1"
private def marker := c (Field.modulus - 2)

/-- Scalar interpretation of this one circuit. The two Bool constants fix
their wires, each Bool conjunction selects its second bit or zero, and
each one-field Bool encoding preserves the bit. -/
def program : Program := {
  instructions := [
    .input .public "%input_expected",
    .input .private "%input_$helper1",
    .boolean flag,
    .input .private "%input_$helper4",
    .input .private "%input_$helper9",
    .input .private "%input_$helper12",
    .input .private "%input_$helper16",
    .equal (r "%v0") u,
    .equal (r "%v1") z,
    .select u (r "%v0") (r "%v1") "%v2",
    .select flag (r "%v0") (r "%v1") "%v3",
    .select (r "%v2") (r "%v3") z "%v4",
    .equal (r "%v5") (r "%v4"),
    .testEq (r "%input_$helper4") z "%v6",
    .select (r "%v5") u (r "%v6") "%v7",
    .assert (r "%v7"),
    .testEq (r "%input_$helper9") z "%v8",
    .select (r "%v5") u (r "%v8") "%v9",
    .assert (r "%v9"),
    .testEq flag z "%v10",
    .select (r "%v10") (r "%v0") (r "%v1") "%v11",
    .select (r "%v2") (r "%v11") z "%v12",
    .equal (r "%v13") (r "%v12"),
    .testEq (r "%input_$helper12") z "%v14",
    .select (r "%v13") u (r "%v14") "%v15",
    .assert (r "%v15"),
    .testEq (r "%input_$helper16") z "%v16",
    .select (r "%v13") u (r "%v16") "%v17",
    .assert (r "%v17"),
    .testEq (r "%input_$helper4") expected "%v18",
    .select flag (r "%v18") u "%v19",
    .assert (r "%v19"),
    .testEq (r "%input_$helper9") expected "%v20",
    .select flag (r "%v20") u "%v21",
    .assert (r "%v21"),
    .testEq (r "%input_$helper12") expected "%v22",
    .select (r "%v10") (r "%v22") u "%v23",
    .assert (r "%v23"),
    .testEq (r "%input_$helper16") expected "%v24",
    .select (r "%v10") (r "%v24") u "%v25",
    .assert (r "%v25"),
    .impact u [c 16, u, u, marker, expected],
    .impact u [c 12, u, marker, expected],
    .impact u [c 16, u, u, marker, z],
    .impact u [c 17, u, u, marker, expected],
    .impact u [c 145],
    .output [expected]]
  outputArity := 1
  communicationsCommitment := true
}

def groups (x : Scalar) : List (List Scalar) :=
  let field := scalar (Field.modulus - 2)
  [[scalar 16, one, one, field, x], [scalar 12, one, field, x],
   [scalar 16, one, one, field, zero], [scalar 17, one, one, field, x], [scalar 145]]

def slots (x : Scalar) (choice : _root_.Bool) : List Scalar :=
  if choice then [one, x, x, zero, zero] else [zero, zero, zero, x, x]

theorem sound (hash : Hash) (x : Scalar) (inputs : List Scalar)
    (w : Assignment) (view : List (List Scalar))
    (sat : CircuitSatisfies hash program ⟨[x], inputs⟩ w view) :
    (∃ choice, inputs = slots x choice) ∧ view = groups x ∧
      program.returns w = [x] ∧ program.skips w = List.replicate 5 none := by
  have pub : [w "%input_expected"] = [x] := sat.publicInputs
  have hx := (List.cons.inj pub).1
  refine ⟨?_, ?_, ?_, by rfl⟩
  · have priv : program.inputValues .private w = inputs := sat.privateInputs
    rw [← priv]
    have cs := sat.instructions
    simp [program, Instruction.Holds, Operand.read, r, flag, expected, u, z,
      hx, zero_ne_one.symm] at cs
    change ∃ choice, [w "%input_$helper1", w "%input_$helper4", w "%input_$helper9",
      w "%input_$helper12", w "%input_$helper16"] = slots x choice
    clear priv sat pub hx
    obtain ⟨choice, rest⟩ := cs
    simp only [and_assoc] at rest
    repeat obtain ⟨wire, rest⟩ := rest
    rcases choice with no | yes
    · refine ⟨false, ?_⟩
      simp_all [slots, bit, decide_eq_true_eq, zero_ne_one, zero_ne_one.symm] <;> grind
    · refine ⟨true, ?_⟩
      simp_all [slots, bit, decide_eq_true_eq, zero_ne_one, zero_ne_one.symm] <;> grind
  · rw [← sat.groups]
    simp [Program.groups, program, groups, Operand.read, expected, r, u, z, c, marker, hx]
  · change [w "%input_expected"] = [x]
    exact pub

private def witness (x : Scalar) (choice : _root_.Bool) : Assignment
  | "%input_expected" => x
  | "%input_$helper1" | "%v3" | "%v4" | "%v5" => bit choice
  | "%input_$helper4" | "%input_$helper9" => if choice then x else zero
  | "%input_$helper12" | "%input_$helper16" => if choice then zero else x
  | "%v1" => zero
  | "%v6" | "%v8" => bit (decide ((if choice then x else zero) = zero))
  | "%v10" | "%v11" | "%v12" | "%v13" => bit (!choice)
  | "%v14" | "%v16" => bit (decide ((if choice then zero else x) = zero))
  | "%v18" | "%v20" => bit (decide ((if choice then x else zero) = x))
  | "%v22" | "%v24" => bit (decide ((if choice then zero else x) = x))
  | _ => one

theorem complete (hash : Hash) (x : Scalar) (choice : _root_.Bool) :
    ∃ w, CircuitSatisfies hash program ⟨[x], slots x choice⟩ w (groups x) := by
  refine ⟨witness x choice, ⟨?_, rfl, ?_, rfl⟩⟩
  · cases choice <;> simp [program, Instruction.Holds, Operand.read, flag, expected, r, u, z, witness, bit,
      zero_ne_one, zero_ne_one.symm]
  · cases choice <;> rfl

open Lean

/-- Restrict the six typed instructions to their exact operands and positions.
All other instructions use the existing scalar decoder. -/
private def typedRow (index : Nat) : Option (Json × Instruction) :=
  match index with
  | 7 => some (json% {"op":"load_constant","output":"%v0","type":"Bool","encoding":["0x01"]},
      .equal (r "%v0") u)
  | 8 => some (json% {"op":"load_constant","output":"%v1","type":"Bool","encoding":["0x00"]},
      .equal (r "%v1") z)
  | 11 => some (json% {"op":"and","inputs":["%v2","%v3"],"output":"%v4"},
      .select (r "%v2") (r "%v3") z "%v4")
  | 12 => some (json% {"op":"encode","input":"%v4","outputs":["%v5"]},
      .equal (r "%v5") (r "%v4"))
  | 21 => some (json% {"op":"and","inputs":["%v2","%v11"],"output":"%v12"},
      .select (r "%v2") (r "%v11") z "%v12")
  | 22 => some (json% {"op":"encode","input":"%v12","outputs":["%v13"]},
      .equal (r "%v13") (r "%v12"))
  | _ => none

def decode (root : Json) : Except String Program := do
  let rows ← NativeRelationJson.arrayField root "instructions"
  let header ← NativeRelationJson.decode (.obj ((← root.getObj?).insert "instructions" (.arr #[])))
  let instructions ← rows.toList.zipIdx.mapM fun (row, i) => do
    match typedRow i with
    | none => NativeRelationJson.decodeInstruction row
    | some (required, meaning) =>
      unless row == required do throw s!"unexpected Bool instruction {i}"
      pure meaning
  pure {header with instructions}

def checked (root : Json) : _root_.Bool :=
  match decode root with
  | .ok p => decide (p = program)
  | .error _ => false

/-- Exact relation for either rewrite mode after checking the emitted JSON.
These five groups exclude transaction headers and provider activity. -/
theorem decoded_iff (root : Json) (ok : checked root = true)
    (hash : Hash) (x : Scalar) (inputs : List Scalar) (view : List (List Scalar)) :
    (∃ p w, decode root = .ok p ∧ CircuitSatisfies hash p ⟨[x], inputs⟩ w view) ↔
      (∃ choice, inputs = slots x choice) ∧ view = groups x := by
  cases decoded : decode root with
  | error _ => simp [checked, decoded] at ok
  | ok p =>
    have exactProgram : p = program := by simpa [checked, decoded] using ok
    subst p
    constructor
    · rintro ⟨_, w, eq, sat⟩
      cases eq
      have result := sound hash x inputs w view sat
      exact ⟨result.1, result.2.1⟩
    · rintro ⟨⟨choice, rfl⟩, rfl⟩
      obtain ⟨w, sat⟩ := complete hash x choice
      exact ⟨program, w, rfl, sat⟩

end Noctium.GuardedWitnessRelation
