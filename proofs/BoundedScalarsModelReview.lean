import Noctium.Backend.NativeProducer
import Noctium.Verification.GenericStateEncoding
import Noctium.Backend.ArtifactBytes
import Noctium.Verification.BoundedScalarsRelation

/-! Local obligations for the operation model change from ada1574c.
The assertion update starts from an empty list. Each update preserves
uniqueness. This comparison excludes arbitrary duplicate initial lists.
Since a5c15c49 a comparison row also requires that both operands have the
width of the row. `circuit_rows_agree` shows that this requirement admits
the same assignments of the BoundedScalars circuit as before. -/
namespace Noctium.BoundedScalarsModelReview
open Backend.Native

theorem assertion_step (s : State) (t : Term) (unique : s.establishedAssertions.Nodup) :
    s.assertionsWith t = (t :: s.establishedAssertions).eraseDups ∧
    (s.assertionsWith t).Nodup := by
  have kept : (s.establishedAssertions.filter fun x => !(x == t)).Nodup :=
    List.Pairwise.filter _ unique
  constructor
  · rw [List.eraseDups_cons, Verification.GenericStateEncoding.eraseDups_eq_self_of_nodup _ kept]
    rfl
  · apply List.nodup_cons.mpr
    exact ⟨by simp, kept⟩

def updates (s : State) (ts : List Term) : State :=
  ts.foldl (fun acc t => {acc with establishedAssertions := acc.assertionsWith t}) s

theorem assertion_history (ts : List Term) (s : State) (unique : s.establishedAssertions.Nodup) :
    (updates s ts).establishedAssertions =
      ts.foldl (fun xs t => (t :: xs).eraseDups) s.establishedAssertions := by
  induction ts generalizing s with
  | nil => rfl
  | cons t rest ih =>
    have step := assertion_step s t unique
    unfold updates
    rw [List.foldl_cons, List.foldl_cons, ← step.1]
    exact ih {s with establishedAssertions := s.assertionsWith t} step.2

theorem original_byte_limit (bytes : Verification.ArtifactBytes.Bytes) :
    Verification.ArtifactBytes.parse bytes =
      Verification.ArtifactBytes.parseWithLimit 65536 bytes := by rfl

open Verification Verification.NativeRelation in
/-- States what a row required before comparison rows had operand bounds. -/
def HoldsWithoutBounds (hash : Hash) (w : Assignment) : Instruction → Prop
  | .lessThan a b width destination =>
      (a.read w).val < 2 ^ width → (b.read w).val < 2 ^ width →
        w destination = bit (decide ((a.read w).val < (b.read w).val))
  | other => other.Holds hash w

open Verification Verification.NativeRelation in
theorem comparison_row {hash : Hash} {w : Assignment} {a b : Operand} {width : Nat}
    {destination : String} (left : (a.read w).val < 2 ^ width)
    (right : (b.read w).val < 2 ^ width) :
    HoldsWithoutBounds hash w (.lessThan a b width destination) ↔
      Instruction.Holds hash w (.lessThan a b width destination) :=
  ⟨fun row => ⟨⟨comparison_bounded left, comparison_bounded right⟩, row left right⟩,
    fun row _ _ => row.2⟩

open Verification Verification.NativeRelation in
theorem circuit_row (hash : Hash) (w : Assignment)
    (expected : (w "%input_expected").val < 2 ^ 9) (sum : (w "%v1").val < 2 ^ 9)
    (old : (w "%input_old").val < 2 ^ 9) :
    ∀ row ∈ BoundedScalarsRelation.program.instructions,
      (HoldsWithoutBounds hash w row ↔ row.Holds hash w) := by
  have limit : (Operand.read w (.immediate (scalar 511))).val < 2 ^ 9 :=
    show (scalar 511).val < 2 ^ 9 from by decide
  simp only [BoundedScalarsRelation.program, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals first
    | exact comparison_row expected limit
    | exact comparison_row sum limit
    | exact comparison_row old limit
    | exact Iff.rfl
    | simp

open Verification Verification.NativeRelation in
theorem circuit_rows_agree (hash : Hash) (w : Assignment) :
    (∀ row ∈ BoundedScalarsRelation.program.instructions, HoldsWithoutBounds hash w row) ↔
      ∀ row ∈ BoundedScalarsRelation.program.instructions, row.Holds hash w := by
  have expected : .bits (.reference "%input_expected") 9 ∈
      BoundedScalarsRelation.program.instructions := by simp [BoundedScalarsRelation.program]
  have sum : .bits (.reference "%v1") 9 ∈
      BoundedScalarsRelation.program.instructions := by simp [BoundedScalarsRelation.program]
  have old : .bits (.reference "%input_old") 9 ∈
      BoundedScalarsRelation.program.instructions := by simp [BoundedScalarsRelation.program]
  constructor
  · intro rows row inside
    exact (circuit_row hash w (rows _ expected) (rows _ sum) (rows _ old) row inside).mp
      (rows row inside)
  · intro rows row inside
    exact (circuit_row hash w (rows _ expected) (rows _ sum) (rows _ old) row inside).mpr
      (rows row inside)

end Noctium.BoundedScalarsModelReview
