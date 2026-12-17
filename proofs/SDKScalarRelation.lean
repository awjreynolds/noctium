import Noctium.Verification.NativeRelationJson

namespace Noctium.SDKScalarRelation

open Lean Verification NativeRelation NativeRelationJson

private def ref (name : String) : Operand := .reference name
private def imm (n : Nat) : Operand := .immediate (scalar n)
private def eq1 (name : String) (value : Operand) (wire : String) : Instruction :=
  .testEq (ref name) value wire
private def assert (wire : String) : Instruction := .assert (ref wire)

/-- The relation emitted for TypedWitness.ScalarWitness.claim. The callback
results occupy distinct private inputs even when the operation checks the same
value more than once. -/
def program : Program := {
  instructions := [
    .input .public "%input_expected",
    .bits (ref "%input_expected") 8,
    .input .private "%input_seed",
    .bits (ref "%input_seed") 8,
    .input .private "%input_$helper3",
    .bits (ref "%input_$helper3") 8,
    .input .private "%input_$helper6",
    .bits (ref "%input_$helper6") 8,
    .input .private "%input_$helper9",
    .bits (ref "%input_$helper9") 8,
    .input .private "%input_$helper12",
    .bits (ref "%input_$helper12") 8,
    .input .private "%input_$helper15",
    .bits (ref "%input_$helper15") 8,
    eq1 "%input_$helper3" (imm 1) "%v0",
    assert "%v0",
    eq1 "%input_$helper6" (imm 1) "%v1",
    assert "%v1",
    eq1 "%input_$helper12" (imm 1) "%v2",
    assert "%v2",
    eq1 "%input_$helper9" (ref "%input_expected") "%v3",
    assert "%v3",
    eq1 "%input_$helper15" (ref "%input_expected") "%v4",
    assert "%v4",
    .impact (imm 1) [imm 16, imm 1, imm 1, imm (Field.modulus - 2), ref "%input_expected"],
    .impact (imm 1) [imm 12, imm 1, imm (Field.modulus - 2), ref "%input_expected"],
    .impact (imm 1) [imm 16, imm 1, imm 1, imm (Field.modulus - 2), imm 0],
    .impact (imm 1) [imm 17, imm 1, imm 1, imm (Field.modulus - 2), ref "%input_expected"],
    .impact (imm 1) [imm 145],
    .output []
  ]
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

def slots (expected seed : Scalar) : List Scalar :=
  [seed, one, one, expected, one, expected]

/-- Only the seed and three expected-value wires differ from one on the
referenced wires. Supply one on all unused wires too. -/
private def witness (expected seed : Scalar) : Assignment := fun name =>
  if name == "%input_seed" then seed
  else if name == "%input_expected" || name == "%input_$helper9" || name == "%input_$helper15"
    then expected
  else one

private theorem assertion_for (hash : Hash) {streams : InputStreams} {view : List (List Scalar)}
    (w : Assignment) (sat : CircuitSatisfies hash program streams w view)
    (a : Operand) (constant : Operand) (wire : String)
    (testMember : .testEq a constant wire ∈ program.instructions)
    (assertMember : .assert (.reference wire) ∈ program.instructions) :
    a.read w = constant.read w := by
  have testHold := sat.instructions _ testMember
  have assertHold := sat.instructions _ assertMember
  change w wire = bit (decide (a.read w = constant.read w)) at testHold
  change w wire ≠ zero at assertHold
  exact test_eq_assert_sound _ _ _ testHold assertHold

theorem sound (hash : Hash) (expected : Scalar) (privateValues : List Scalar)
    (w : Assignment) (view : List (List Scalar))
    (sat : CircuitSatisfies hash program ⟨[expected], privateValues⟩ w view) :
    expected.val < 256 ∧
    privateValues = slots expected (w "%input_seed") ∧
    (w "%input_seed").val < 256 ∧
    view = groups expected ∧ program.returns w = [] ∧
    program.skips w = List.replicate 5 none := by
  have publicValues : program.inputValues .public w = [expected] := sat.publicInputs
  have expectedWire : w "%input_expected" = expected := by
    change [w "%input_expected"] = [expected] at publicValues
    exact (List.cons.inj publicValues).1
  have privateBindings :
      program.inputValues .private w =
        [w "%input_seed", w "%input_$helper3", w "%input_$helper6",
         w "%input_$helper9", w "%input_$helper12", w "%input_$helper15"] := by
    change [w "%input_seed", w "%input_$helper3", w "%input_$helper6",
      w "%input_$helper9", w "%input_$helper12", w "%input_$helper15"] = _
    rfl
  have privateValuesExact : privateValues =
      [w "%input_seed", w "%input_$helper3", w "%input_$helper6",
       w "%input_$helper9", w "%input_$helper12", w "%input_$helper15"] :=
    sat.privateInputs.symm.trans privateBindings
  have rangeExpected : (w "%input_expected").val < 256 := by
    have row := sat.instructions (.bits (ref "%input_expected") 8) (by simp [program])
    have bound := range_constraint_bound hash w (ref "%input_expected") 8 row
    change (w "%input_expected").val ≤ 255 at bound
    omega
  have rangeSeed : (w "%input_seed").val < 256 := by
    have row := sat.instructions (.bits (ref "%input_seed") 8) (by simp [program])
    have bound := range_constraint_bound hash w (ref "%input_seed") 8 row
    change (w "%input_seed").val ≤ 255 at bound
    omega
  have helper3 := assertion_for hash w sat (ref "%input_$helper3") (imm 1) "%v0"
    (by simp [program, eq1, ref, imm]) (by simp [program, assert, ref])
  have helper6 := assertion_for hash w sat (ref "%input_$helper6") (imm 1) "%v1"
    (by simp [program, eq1, ref, imm]) (by simp [program, assert, ref])
  have helper12 := assertion_for hash w sat (ref "%input_$helper12") (imm 1) "%v2"
    (by simp [program, eq1, ref, imm]) (by simp [program, assert, ref])
  have helper9 := assertion_for hash w sat (ref "%input_$helper9") (ref "%input_expected") "%v3"
    (by simp [program, eq1, ref, imm]) (by simp [program, assert, ref])
  have helper15 := assertion_for hash w sat (ref "%input_$helper15") (ref "%input_expected") "%v4"
    (by simp [program, eq1, ref, imm]) (by simp [program, assert, ref])
  change w "%input_$helper3" = one at helper3
  change w "%input_$helper6" = one at helper6
  change w "%input_$helper12" = one at helper12
  change w "%input_$helper9" = w "%input_expected" at helper9
  change w "%input_$helper15" = w "%input_expected" at helper15
  have oneMod : 1 % Field.modulus = 1 := by decide
  have zeroMod : 0 % Field.modulus = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
  · rw [← expectedWire]
    exact rangeExpected
  · rw [privateValuesExact]
    change [w "%input_seed", w "%input_$helper3", w "%input_$helper6",
      w "%input_$helper9", w "%input_$helper12", w "%input_$helper15"] =
      [w "%input_seed", one, one, expected, one, expected]
    rw [helper3, helper6, helper12, helper9, helper15]
    rw [expectedWire]
  · exact rangeSeed
  · rw [← sat.groups]
    simp [Program.groups, program, groups, ref, imm, Operand.read, eq1, assert,
      scalar, one, zero, oneMod, zeroMod, expectedWire]

theorem complete (hash : Hash) (expected seed : Scalar)
    (expectedBound : expected.val < 256) (seedBound : seed.val < 256) :
    ∃ w, CircuitSatisfies hash program ⟨[expected], slots expected seed⟩ w (groups expected) := by
  refine ⟨witness expected seed, ⟨?_, rfl, rfl, rfl⟩⟩
  simp [program, Instruction.Holds, Operand.read, witness, ref, imm, eq1, assert,
    scalar, one, zero, bit, expectedBound, seedBound, show 1 % Field.modulus = 1 by decide]

def decode (root : Json) : Except String Program := NativeRelationJson.decode root

/-- The retained JSON is accepted only when every header and instruction
decodes to this independently stated operation relation. -/
def checked (root : Json) : Bool :=
  match decode root with
  | .error _ => false
  | .ok decoded => decide (decoded = program)

theorem decode_checked (root : Json) (ok : checked root = true) :
    decode root = .ok program := by
  cases decoded : decode root with
  | error error => simp [checked, decoded] at ok
  | ok value =>
    have identity : value = program := by simpa [checked, decoded] using ok
    simp [identity]

theorem decoded_iff (root : Json) (ok : checked root = true)
    (hash : Hash) (expected : Scalar) (privateValues : List Scalar)
    (w : Assignment) (view : List (List Scalar)) :
    (∃ parsed, decode root = .ok parsed ∧
      CircuitSatisfies hash parsed ⟨[expected], privateValues⟩ w view) ↔
      CircuitSatisfies hash program ⟨[expected], privateValues⟩ w view := by
  have exactDecode := decode_checked root ok
  constructor
  · rintro ⟨parsed, decoded, sat⟩
    rw [exactDecode] at decoded
    cases decoded
    exact sat
  · intro sat
    exact ⟨program, exactDecode, sat⟩

end Noctium.SDKScalarRelation
