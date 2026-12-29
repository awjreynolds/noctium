import Noctium.Verification.ReusePacking

/-! Packed bytes with and without literal zeros. -/
namespace ReusePackingTests

open Lean Noctium Noctium.Backend Noctium.Verification ReuseSemantics NativeRelation

open Noctium.Backend.Zkir.Internal (packBytes)

private def packed (bytes : List String) : String × List String :=
  let run := (packBytes bytes).run {}
  (run.1, run.2.instructions.toList.filterMap opcode)

-- A literal zero byte emits nothing. A run of them scales once.
#guard packed ["0x00", "0x00"] == ("0x00", [])
#guard packed ["a", "0x00", "0x00"] == ("a", [])
#guard packed ["0x00", "0x00", "a"] == ("%v0", ["mul"])
#guard packed ["a", "b"] == ("%v1", ["mul", "add"])
#guard packed ["a", "0x00", "0x00", "b"] == ("%v2", ["mul", "mul", "add"])

/-- The field rows of the existing native relation. -/
private def fieldRows : Evaluator := fun row values =>
  match row.op, values.a, values.b with
  | some (.str "add"), some [.native x], some [.native y] => some [.native (scalar (x + y)).val]
  | some (.str "mul"), some [.native x], some [.native y] => some [.native (scalar (x * y)).val]
  | _, _, _ => none

private theorem fieldRows_arithmetic : ReusePacking.Arithmetic fieldRows where
  add _ _ _ _ := rfl
  mul _ _ _ _ := rfl

private def names : List String := ["%input_a", "0x00", "%input_b"]

/-- Every premise holds at once: two named bytes around a literal zero. -/
example : ∃ extended : Values, Accepts fieldRows extended
      ((packBytes names).run {}).2.instructions.toList ∧
    readText extended ((packBytes names).run {}).1 =
      some (.native (7 + 256 * (0 + 256 * 9))) := by
  let assignment : Values := fun name => .native (if name = "%input_a" then 7 else 9)
  have reads : readTexts assignment names = some ([7, 0, 9].map .native) := by
    refine ReuseRuns.reads_cons.mpr ⟨_, _, rfl, by simp [readText, assignment], ?_⟩
    refine ReuseRuns.reads_cons.mpr ⟨_, _, rfl, ReusePacking.read_zero _, ?_⟩
    exact ReuseRuns.reads_cons.mpr ⟨_, _, rfl, by simp [readText, assignment], rfl⟩
  have source : ∀ text ∈ names, ReuseCache.Below 0 text := by
    simp only [names, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨.source _ "a", .zero _, .source _ "b"⟩
  have exact := ReusePacking.packBytes_exact (layout := fun _ => .null) fieldRows_arithmetic
    (state := {}) (.empty _) (by simp [ReuseTrace.Rejected]) source
    (xs := [7, 0, 9]) (by decide) (by decide)
  obtain ⟨extended, same, accepted⟩ := exact.2 assignment (by simp [Accepts]) reads
  refine ⟨extended, accepted, exact.1 extended accepted ?_⟩
  rw [same.reads source, reads]

/-- info: 'Noctium.Verification.ReusePacking.packBytes_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReusePacking.packBytes_exact

end ReusePackingTests
