import Noctium.Verification.ReuseSemantics

/-! Every reuse in the lowerer is one cache lookup. `cachedRow` is that shape:
return the earlier output for a key, or emit one row and remember it. Each
production helper is equal to it by definition, so later results speak about
the helpers themselves. -/
namespace Noctium.Verification.ReuseCache

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics
open Noctium.Zkir (WrittenRow)

/-- No name the allocator can still hand out. -/
def Below (next : Nat) (text : String) : Prop :=
  ∀ index, next ≤ index → text ≠ freshName index

theorem Below.mono {before after : Nat} {text : String} (below : Below before text)
    (le : before ≤ after) : Below after text :=
  fun index bound => below index (Nat.le_trans le bound)

theorem Below.fresh {next index : Nat} (allocated : index < next) :
    Below next (freshName index) := by
  intro other bound equal
  have := ScalarInstructionEncoding.fresh_name_injective equal
  omega

/-- A name the allocator has already handed out. -/
def Allocated (next : Nat) (text : String) : Prop := ∃ index, index < next ∧ text = freshName index

/-- A name made by the allocator. -/
def Named (text : String) : Prop := ∃ index, text = freshName index

theorem Allocated.named {next : Nat} {text : String} (allocated : Allocated next text) :
    Named text := allocated.elim fun index held => ⟨index, held.2⟩

theorem Allocated.fresh {next index : Nat} (inside : index < next) :
    Allocated next (freshName index) := ⟨index, inside, rfl⟩

theorem Allocated.mono {before after : Nat} {text : String} (allocated : Allocated before text)
    (le : before ≤ after) : Allocated after text := by
  obtain ⟨index, inside, same⟩ := allocated
  exact ⟨index, Nat.lt_of_lt_of_le inside le, same⟩

theorem Allocated.below {next : Nat} {text : String} (allocated : Allocated next text) :
    Below next text := by
  obtain ⟨index, inside, rfl⟩ := allocated
  exact Below.fresh inside

private theorem freshName_front (index : Nat) :
    (freshName index).toList.take 2 = ['%', 'v'] := by
  simp only [freshName, Nat.toString_eq_repr, String.toList_append]
  rfl

private theorem below_of_front {next : Nat} {text : String}
    (front : text.toList.take 2 ≠ ['%', 'v']) : Below next text := by
  intro index _ equal
  exact front (equal ▸ freshName_front index)

theorem Below.immediate (next number : Nat) : Below next (fieldImmediate number) := by
  apply below_of_front
  simp only [fieldImmediate, String.toList_append]
  intro equal
  cases equal

theorem Below.zero (next : Nat) : Below next "0x00" := below_of_front (by decide)
theorem Below.one (next : Nat) : Below next "0x01" := below_of_front (by decide)
theorem Below.scale (next : Nat) : Below next "0x0001" := below_of_front (by decide)

theorem Below.source (next : Nat) (name : String) : Below next ("%input_" ++ name) := by
  apply below_of_front
  rw [String.toList_append]
  intro equal
  cases equal

/-- Return the output already recorded for `key`, or emit `row` and record it. -/
def cachedRow (key : Zkir.ExpressionKey) (row : String → WrittenRow) :
    StateM LowerState String := do
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  modify fun state => {state with rows := state.rows.push (.row (row output))}
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  return output

theorem cachedRow_hit {key : Zkir.ExpressionKey} {row : String → WrittenRow} {state : LowerState}
    {output : String} (hit : state.expressions.lookup key = some output) :
    (cachedRow key row).run state = (output, state) := by
  simp [cachedRow, hit]
  rfl

theorem cachedRow_miss {key : Zkir.ExpressionKey} {row : String → WrittenRow} {state : LowerState}
    (miss : state.expressions.lookup key = none) :
    (cachedRow key row).run state = (freshName state.next, {state with
      next := state.next + 1
      rows := state.rows.push (.row (row (freshName state.next)))
      expressions := (key, freshName state.next) :: state.expressions}) := by
  simp [cachedRow, miss, fresh, freshName, StateT.run_get]
  rfl

/-- Close a goal whose left side spells out one cache lookup inline. -/
macro "cached_shape " key:term : tactic => `(tactic| (
  funext state
  cases hit : List.lookup $key state.expressions <;>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, cachedRow, hit] <;> rfl))

/-- One fresh name per item, in order. -/
theorem fresh_names (items : List α) (state : LowerState) :
    (items.mapM fun _ => fresh).run state =
      ((List.range items.length).map fun index => freshName (state.next + index),
        {state with next := state.next + items.length}) := by
  induction items generalizing state with
  | nil => rfl
  | cons item rest ih =>
    rw [List.mapM_cons]
    have one : fresh.run state = (freshName state.next, {state with next := state.next + 1}) := rfl
    simp only [StateT.run_bind, one]
    change (_ :: ((rest.mapM fun _ => fresh).run {state with next := state.next + 1}).1,
      ((rest.mapM fun _ => fresh).run {state with next := state.next + 1}).2) = _
    rw [ih]
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

end Noctium.Verification.ReuseCache
