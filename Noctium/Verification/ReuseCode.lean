import Noctium.Verification.ReuseCache

/-! Where a lowering reads its caches. A `Code` spells an operation out so that
a lookup is the only step that can see a cache, and records what each lookup
found and in which state. -/
namespace Noctium.Verification.ReuseCode

open Lean Noctium.Backend Zkir ReuseCache

/-- The same state with both caches empty. -/
def forget (state : LowerState) : LowerState :=
  {state with expressions := [], pointCoordinates := []}

/-- The operation cannot see either cache. Its result, rows and names are the
same with both caches empty, and it adds the same entries. -/
def Blind (operation : StateM LowerState α) : Prop :=
  ∀ state, operation.run state =
    let alone := operation.run (forget state)
    (alone.1, {alone.2 with
      expressions := alone.2.expressions ++ state.expressions
      pointCoordinates := alone.2.pointCoordinates ++ state.pointCoordinates})

/-- An operation as a sequence of steps. Only `row` and `point` read a cache. -/
inductive Code : Type → Type 1
  | done (value : α) : Code α
  | step (operation : StateM LowerState β) (blind : Blind operation) (next : β → Code α) : Code α
  | row (key : Zkir.ExpressionKey) (next : Option String → Code α) : Code α
  | point (name : String) (next : Option (String × String) → Code α) : Code α

/-- The operation a code spells out. -/
def Code.run : Code α → StateM LowerState α
  | .done value => pure value
  | .step operation _ next => do (next (← operation)).run
  | .row key next => do (next ((← get).expressions.lookup key)).run
  | .point name next => do (next ((← get).pointCoordinates.lookup name)).run

def Code.bind : Code α → (α → Code β) → Code β
  | .done value, after => after value
  | .step operation blind next, after => .step operation blind fun value => (next value).bind after
  | .row key next, after => .row key fun found => (next found).bind after
  | .point name next, after => .point name fun found => (next found).bind after

theorem Code.run_bind (code : Code α) (after : α → Code β) :
    (code.bind after).run = code.run >>= fun value => (after value).run := by
  induction code with
  | done => simp [Code.bind, Code.run]
  | step _ _ _ ih | row _ _ ih | point _ _ ih => simp [Code.bind, Code.run, ih]

/-- What a lookup returned. -/
inductive Found where
  | row (key : Zkir.ExpressionKey) (out : String)
  | point (name x y : String)

/-- The cache of `state` holds the entry. -/
def Found.In (state : LowerState) : Found → Prop
  | .row key out => (key, out) ∈ state.expressions
  | .point name x y => (name, (x, y)) ∈ state.pointCoordinates

/-- Run from `state`, the code makes a lookup in state `here` that finds `found`. -/
def Code.Finds : Code α → LowerState → LowerState → Found → Prop
  | .done _, _, _, _ => False
  | .step operation _ next, state, here, found =>
    (next (operation.run state).1).Finds (operation.run state).2 here found
  | .row key next, state, here, found =>
    (here = state ∧ ∃ out, state.expressions.lookup key = some out ∧ found = .row key out) ∨
      (next (state.expressions.lookup key)).Finds state here found
  | .point name next, state, here, found =>
    (here = state ∧ ∃ pair, state.pointCoordinates.lookup name = some pair ∧
      found = .point name pair.1 pair.2) ∨
      (next (state.pointCoordinates.lookup name)).Finds state here found

theorem Code.finds_in {code : Code α} {state here : LowerState} {found : Found}
    (finds : code.Finds state here found) : found.In here := by
  induction code generalizing state with
  | done => exact finds.elim
  | step _ _ _ ih => exact ih _ finds
  | row _ _ ih =>
    rcases finds with ⟨rfl, out, hit, rfl⟩ | later
    · exact ScalarValidationMeaning.lookup_member hit
    · exact ih _ later
  | point _ _ ih =>
    rcases finds with ⟨rfl, out, hit, rfl⟩ | later
    · exact ScalarValidationMeaning.lookup_member hit
    · exact ih _ later

theorem Code.finds_bind {code : Code α} {after : α → Code β} {state here : LowerState}
    {found : Found} : (code.bind after).Finds state here found ↔ code.Finds state here found ∨
      (after (code.run.run state).1).Finds (code.run.run state).2 here found := by
  induction code generalizing state with
  | done => exact ⟨.inr, fun found => found.elim False.elim id⟩
  | step _ _ _ ih => exact ih _
  | row _ _ ih | point _ _ ih =>
    simp only [Code.bind, Code.Finds, or_assoc]
    exact or_congr_right (ih _)

theorem blind_pure (value : α) : Blind (pure value : StateM LowerState α) := fun _ => rfl

/-- `state` is `alone` with older cache entries behind its own. -/
def Behind (alone state : LowerState) : Prop :=
  ∃ rows points, state = {alone with
    expressions := alone.expressions ++ rows
    pointCoordinates := alone.pointCoordinates ++ points}

private theorem lookup_front [BEq α] {key : α} {front back : List (α × β)}
    (missing : (front ++ back).lookup key = none) : front.lookup key = none := by
  induction front with
  | nil => rfl
  | cons entry rest ih =>
    cases same : key == entry.1 with
    | true => simp [List.lookup, same] at missing
    | false =>
      simp only [List.cons_append, List.lookup, same] at missing ⊢
      exact ih missing

/-- A code cannot hide a dependence on older entries. If it finds nothing, it
runs as if they were not there. -/
theorem Code.unseen {code : Code α} {alone state : LowerState} (behind : Behind alone state)
    (none : ∀ here found, ¬ code.Finds state here found) :
    (code.run.run state).1 = (code.run.run alone).1 ∧
      Behind (code.run.run alone).2 (code.run.run state).2 := by
  induction code generalizing alone state with
  | done => exact ⟨rfl, behind⟩
  | step operation blind next ih =>
    obtain ⟨rows, points, same⟩ := behind
    have forgotten : forget state = forget alone := by rw [same]; rfl
    have value : (operation.run state).1 = (operation.run alone).1 := by
      rw [blind state, blind alone, forgotten]
    have after : Behind (operation.run alone).2 (operation.run state).2 := by
      refine ⟨rows, points, ?_⟩
      rw [blind state, blind alone, forgotten, same]
      simp [List.append_assoc]
    have rest := ih _ after none
    rw [value] at rest
    show ((next (operation.run state).1).run.run (operation.run state).2).1 =
        ((next (operation.run alone).1).run.run (operation.run alone).2).1 ∧
      Behind ((next (operation.run alone).1).run.run (operation.run alone).2).2
        ((next (operation.run state).1).run.run (operation.run state).2).2
    rwa [value]
  | row key next ih =>
    have missing : state.expressions.lookup key = Option.none := by
      cases hit : state.expressions.lookup key with
      | none => rfl
      | some out => exact (none state (.row key out) (.inl ⟨rfl, out, hit, rfl⟩)).elim
    have older : alone.expressions.lookup key = Option.none := by
      obtain ⟨rows, points, rfl⟩ := behind
      exact lookup_front missing
    have rest := ih (state.expressions.lookup key) behind fun here found finds =>
      none here found (.inr finds)
    show ((next (state.expressions.lookup key)).run.run state).1 =
        ((next (alone.expressions.lookup key)).run.run alone).1 ∧
      Behind ((next (alone.expressions.lookup key)).run.run alone).2
        ((next (state.expressions.lookup key)).run.run state).2
    rw [missing] at rest ⊢
    rwa [older]
  | point name next ih =>
    have missing : state.pointCoordinates.lookup name = Option.none := by
      cases hit : state.pointCoordinates.lookup name with
      | none => rfl
      | some pair =>
        exact (none state (.point name pair.1 pair.2) (.inl ⟨rfl, pair, hit, rfl⟩)).elim
    have older : alone.pointCoordinates.lookup name = Option.none := by
      obtain ⟨rows, points, rfl⟩ := behind
      exact lookup_front missing
    have rest := ih (state.pointCoordinates.lookup name) behind fun here found finds =>
      none here found (.inr finds)
    show ((next (state.pointCoordinates.lookup name)).run.run state).1 =
        ((next (alone.pointCoordinates.lookup name)).run.run alone).1 ∧
      Behind ((next (alone.pointCoordinates.lookup name)).run.run alone).2
        ((next (state.pointCoordinates.lookup name)).run.run state).2
    rw [missing] at rest ⊢
    rwa [older]

end Noctium.Verification.ReuseCode
