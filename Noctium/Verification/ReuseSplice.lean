import Noctium.Verification.ReuseShipped
import Noctium.Verification.ReuseLeaves

/-! One lowering step put in place of another inside a finished program. `Runs`
compares two steps at the point where they run. This file carries that
comparison to the end of the lowering and through the default passes. -/
namespace Noctium.Verification.ReuseSplice

open Lean Noctium.Backend Zkir ReuseSemantics ReuseCache ReuseTrace ReuseReroute ReuseCompiled
  ReuseRuns ReuseShipped
open ShippedRewrites (rewrittenRows)

/-- The operand list `names` at a point of a lowering. Under every assignment
that satisfies the rows emitted so far it reads values of the stated kind. -/
structure Operand (evaluate : Evaluator) (layout : String → Json) (kind : List Value → Prop)
    (names : List String) (state : LowerState) : Prop where
  traced : Traced layout state
  clean : ¬ Rejected state
  below : ∀ text ∈ names, Below state.next text
  reads : ∀ assignment, Accepts evaluate assignment state.instructions.toList →
    ∃ values, kind values ∧ readTexts assignment names = some values

/-- Two steps give the same result on every operand of one kind. -/
def Equivalent [Texts α] [Texts β] (evaluate : Evaluator) (layout : String → Json)
    (kind : List Value → Prop) (names : List String) (first : StateM LowerState α)
    (second : StateM LowerState β) : Prop :=
  ∀ values, kind values → ∃ results fact other,
    Runs evaluate layout names values first results fact ∧
      Runs evaluate layout names values second results other

/-- The two results read the same values. -/
def SameReading (left right : List String) (values : Values) : Prop :=
  readTexts values left = readTexts values right

/-- One text of a result moves to the same place in the other result. -/
theorem SameReading.moved {left right : List String} {index : Nat} (first : index < left.length)
    (second : index < right.length) (length : left.length = right.length)
    (readable : ∀ values, SameReading left right values → (readTexts values left).isSome) :
    Moved (SameReading left right) left[index] right[index] := by
  intro values same
  obtain ⟨results, held⟩ := Option.isSome_iff_exists.mp (readable values same)
  have width := reads_length held
  rw [reads_at held first (by omega), reads_at (same.symm.trans held) second (by omega)]

/-- `first` ran at `state` during a lowering that ended at `final`. Emit the
rows of `second` after it, and let any later operand read `second`'s result in
place of `first`'s. The rows of `first` stay, because later rows may share them.
A step that emits nothing is replaced outright. -/
def Interchange [Texts α] [Texts β] (evaluate : Evaluator) (shipped : Array Json)
    (state final : LowerState) (first : StateM LowerState α) (second : StateM LowerState β) :
    Prop :=
  let kept := (first.run state).2.instructions.toList
  let other := second.run {(first.run state).2 with next := final.next}
  ∃ added after, final.instructions.toList = kept ++ after ∧
    other.2.instructions.toList = kept ++ added ∧
    ∀ later, Each (ReroutedBy (SameReading (texts (first.run state).1) (texts other.1)))
        after later →
      let apart := kept ++ (added ++ later)
      SameBehavior evaluate shipped.toList apart ∧
        ((∀ raw ∈ later, Built raw) →
          SameBehavior evaluate shipped.toList (rewrittenRows apart.toArray).toList)

section Rules

variable {evaluate : Evaluator} {layout : String → Json}

private theorem traced_later {state : LowerState} (traced : Traced layout state) {next : Nat}
    (le : state.next ≤ next) : Traced layout {state with next} where
  rows := fun raw member name shown => (traced.rows raw member name shown).mono le
  cache := traced.cache.imp_right fun entries key out member => by
    have grows : Grows state {state with next} := ⟨le, ⟨[], (List.append_nil _).symm⟩, fun _ member => member⟩
    exact (entries key out member).grows grows
  results := fun key out member => (traced.results key out member).mono le
  coordinates := traced.coordinates
  coordinateNames := fun point x y member =>
    (traced.coordinateNames point x y member).imp (·.mono le) (·.mono le)
  aliases := fun name text member => (traced.aliases name text member).mono le
  byteAliases := fun name bytes member text inside =>
    (traced.byteAliases name bytes member text inside).mono le
  built := traced.built

theorem interchange [Texts α] [Texts β] {kind : List Value → Prop} {names : List String}
    {state final : LowerState} {first : StateM LowerState α} {second : StateM LowerState β}
    (rule : RangeRule evaluate) (operand : Operand evaluate layout kind names state)
    (some_ : ∃ values, kind values) (same : Equivalent evaluate layout kind names first second)
    (grows : Grows (first.run state).2 final) (finish : Traced layout final) :
    Interchange evaluate (rewrittenRows final.instructions) state final first second := by
  obtain ⟨witness, held⟩ := some_
  obtain ⟨_, _, _, left, right⟩ := same witness held
  have one := left state operand.traced operand.clean operand.below
  let start := {(first.run state).2 with next := final.next}
  have traced : Traced layout start := traced_later one.traced grows.next
  have below : ∀ text ∈ names, Below start.next text := fun text member =>
    (operand.below text member).mono (Nat.le_trans one.grows.next grows.next)
  have two := right start traced one.clean below
  obtain ⟨after, rows⟩ := grows.rows
  obtain ⟨added, emitted, quiet⟩ := two.quiet
  refine ⟨added, after, rows, emitted, fun later moved => ?_⟩
  have silent : ∀ values, observations values added = [] := fun values => by
    simp only [observations, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    exact fun raw member => by simp [quiet raw member]
  have agree : ∀ {values}, Accepts evaluate values
      (second.run start).2.instructions.toList →
      SameReading (texts (first.run state).1) (texts (second.run start).1) values := by
    intro values accepted
    have early : Accepts evaluate values (first.run state).2.instructions.toList :=
      fun raw member => accepted raw (two.grows.member member)
    obtain ⟨read, good, given⟩ := operand.reads values fun raw member =>
      early raw (one.grows.member member)
    obtain ⟨_, _, _, left, right⟩ := same read good
    exact ((left state operand.traced operand.clean operand.below).sound values early given).trans
      ((right start traced one.clean below).sound values accepted given).symm
  have exact_ : SameBehavior evaluate final.instructions.toList
      ((first.run state).2.instructions.toList ++ (added ++ later)) := by
    constructor
    · intro values accepted
      rw [rows] at accepted
      obtain ⟨early, _⟩ := Accepts.append.mp accepted
      obtain ⟨read, good, given⟩ := operand.reads values fun raw member =>
        early raw (one.grows.member member)
      obtain ⟨_, _, _, _, right⟩ := same read good
      obtain ⟨extended, kept, done⟩ :=
        (right start traced one.clean below).complete values early given
      have frame : ∀ raw ∈ final.instructions.toList, ∀ name ∈ mentions raw,
          extended name = values name := fun raw member name shown =>
        kept name (finish.rows raw member name shown)
      have agree := agree done
      have others := accepted.frame fun raw member => frame raw (rows ▸ member)
      rw [emitted] at done
      refine ⟨extended, ?_, fun name plain => kept name fun index _ equal =>
        plain ⟨index, equal⟩, ?_⟩
      · exact Accepts.append.mpr ⟨(Accepts.append.mp done).1, Accepts.append.mpr
          ⟨(Accepts.append.mp done).2,
            (rerouted_accepts moved agree).mp (Accepts.append.mp others).2⟩⟩
      · rw [observations_append, observations_append, silent, List.nil_append,
          ← rerouted_observations moved agree, ← observations_append, ← rows,
          observations_frame frame]
    · intro values accepted
      obtain ⟨early, rest⟩ := Accepts.append.mp accepted
      obtain ⟨middle, late⟩ := Accepts.append.mp rest
      have agree := agree (values := values)
        (by rw [emitted]; exact Accepts.append.mpr ⟨early, middle⟩)
      rw [rows]
      exact ⟨Accepts.append.mpr ⟨early, (rerouted_accepts moved agree).mpr late⟩, by
        rw [observations_append, observations_append, observations_append, silent,
          List.nil_append, rerouted_observations moved agree]⟩
  have joined := shipped_apart rule finish.built (fun _ => grows.member) exact_
  refine ⟨joined.1, fun built => joined.2 fun raw member => ?_⟩
  refine (List.mem_append.mp member).elim (fun new => two.traced.built raw ?_) (built raw)
  rw [emitted]
  exact List.mem_append_right _ new

end Rules

end Noctium.Verification.ReuseSplice
