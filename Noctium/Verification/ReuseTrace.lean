import Noctium.Verification.ReuseCode
import Noctium.Verification.ReuseKeys

/-! The cache only ever points at rows already in the output. `Keeps` carries
that invariant through the lowering monad, along with the fact that nothing
emitted so far mentions a name the allocator can still hand out. -/
namespace Noctium.Verification.ReuseTrace

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseCode ReuseKeys
open Noctium.Zkir (WrittenRow)

open Noctium.Backend.Zkir.Internal (rejectLowering encodeFreshOutputs encodeCachedOutputs)

/-- The lowerer marks a rejected source shape with this row. The native
validator refuses it, so no accepted artifact contains one. -/
def Rejected (state : LowerState) : Prop :=
  ∃ message, instruction "noctium_invalid_lowering" [("message", toJson (message : String))] ∈
    state.instructions.toList

theorem instruction_real (op : String) (fields : List (String × Json)) :
    instruction op fields ≠ Json.null := by
  intro equal
  cases equal

/-- A row the compiler wrote from a list of named fields. -/
def Built (raw : Json) : Prop := ∃ op fields, raw = instruction op fields

theorem Built.real {raw : Json} (built : Built raw) : raw ≠ Json.null := by
  obtain ⟨op, fields, rfl⟩ := built
  exact instruction_real op fields

/-- The rows that produced one cached output. Bool conversions, Bool gates and
Jubjub reconstructions cover a short group, every other key covers one row read
back from the key. A reconstruction keeps the two checks of its coordinates. -/
inductive Justified (layout : String → Json) (state : LowerState) :
    Zkir.ExpressionKey → String → Prop
  | row {key : Zkir.ExpressionKey} {outs : List String} {out : String}
      (simple : compound key = false) (real : keyRow layout key outs ≠ Json.null)
      (named : ∀ text ∈ outs, Named text) (slot : outs[position key]? = some out)
      (emitted : keyRow layout key outs ∈ state.instructions.toList) :
      Justified layout state key out
  | nativeToBool {value yes no out : String} (yesNamed : Named yes) (noNamed : Named no)
      (yesRow : keyRow layout ("load_constant:Bool", ["0x01"], none) [yes] ∈
        state.instructions.toList)
      (noRow : keyRow layout ("load_constant:Bool", ["0x00"], none) [no] ∈
        state.instructions.toList)
      (emitted : keyRow layout ("cond_select", [value, yes, no], none) [out] ∈
        state.instructions.toList) :
      Justified layout state ("native_to_bool", [value], none) out
  | boolGate {opcode left right result out : String}
      (known : opcode ∈ ["and", "or", "xor"]) (named : Named result)
      (gate : instruction opcode [("inputs", toJson [left, right]), ("output", toJson result)] ∈
        state.instructions.toList)
      (emitted : keyRow layout ("encode_byte", [result], none) [out] ∈
        state.instructions.toList) :
      Justified layout state ("typed_bool:" ++ opcode, [left, right], none) out
  | jubjubPoint {x y actualX actualY out : String} (xNamed : Named actualX)
      (yNamed : Named actualY)
      (rebuilt : keyRow layout ("from_coordinates_jubjub", [x, y], none) [out] ∈
        state.instructions.toList)
      (opened : instruction "into_coordinates" [("point", toJson out),
        ("outputs", toJson [actualX, actualY])] ∈ state.instructions.toList)
      (xCheck : instruction "constrain_eq" [("a", toJson x), ("b", toJson actualX)] ∈
        state.instructions.toList)
      (yCheck : instruction "constrain_eq" [("a", toJson y), ("b", toJson actualY)] ∈
        state.instructions.toList) :
      Justified layout state ("from_coordinates_jubjub", [x, y], none) out

structure Traced (layout : String → Json) (state : LowerState) : Prop where
  rows : ∀ raw ∈ state.instructions.toList, ∀ name ∈ mentions raw, Below state.next name
  cache : Rejected state ∨ ∀ key out, (key, out) ∈ state.expressions →
    Justified layout state key out
  results : ∀ key out, (key, out) ∈ state.expressions → Allocated state.next out
  coordinates : ∀ point x y, (point, (x, y)) ∈ state.pointCoordinates →
    instruction "into_coordinates" [("point", toJson point), ("outputs", toJson [x, y])] ∈
      state.instructions.toList
  coordinateNames : ∀ point x y, (point, (x, y)) ∈ state.pointCoordinates →
    Allocated state.next x ∧ Allocated state.next y
  aliases : ∀ name text, (name, text) ∈ state.aliases → Below state.next text
  byteAliases : ∀ name bytes, (name, bytes) ∈ state.byteAliases →
    ∀ text ∈ bytes.values, Below state.next text
  built : ∀ raw ∈ state.instructions.toList, Built raw

theorem Traced.empty (layout : String → Json) : Traced layout {} := by
  constructor <;> simp

/-- Lowering only appends rows and cache entries. -/
structure Grows (before after : LowerState) : Prop where
  next : before.next ≤ after.next
  rows : ∃ added, after.instructions.toList = before.instructions.toList ++ added
  cache : ∀ entry ∈ before.expressions, entry ∈ after.expressions

theorem Grows.refl (state : LowerState) : Grows state state :=
  ⟨Nat.le_refl _, ⟨[], by simp⟩, fun _ member => member⟩

theorem Grows.trans {first second third : LowerState} (left : Grows first second)
    (right : Grows second third) : Grows first third := by
  obtain ⟨added, rows⟩ := left.rows
  obtain ⟨more, others⟩ := right.rows
  exact ⟨Nat.le_trans left.next right.next,
      ⟨added ++ more, by rw [others, rows, List.append_assoc]⟩,
    fun entry member => right.cache entry (left.cache entry member)⟩

theorem Grows.member {before after : LowerState} (grows : Grows before after) {raw : Json}
    (member : raw ∈ before.instructions.toList) : raw ∈ after.instructions.toList := by
  obtain ⟨added, rows⟩ := grows.rows
  rw [rows]
  exact List.mem_append_left _ member

theorem Rejected.grows {before after : LowerState} (rejected : Rejected before)
    (grows : Grows before after) : Rejected after := by
  obtain ⟨message, member⟩ := rejected
  exact ⟨message, grows.member member⟩

theorem Justified.grows {layout : String → Json} {before after : LowerState}
    {key : Zkir.ExpressionKey} {out : String} (justified : Justified layout before key out)
    (grows : Grows before after) : Justified layout after key out := by
  cases justified with
  | row simple real named slot emitted => exact .row simple real named slot (grows.member emitted)
  | nativeToBool yesNamed noNamed yesRow noRow emitted =>
    exact .nativeToBool yesNamed noNamed (grows.member yesRow) (grows.member noRow)
        (grows.member emitted)
  | boolGate known named gate emitted =>
    exact .boolGate known named (grows.member gate) (grows.member emitted)
  | jubjubPoint xNamed yNamed rebuilt opened xCheck yCheck =>
    exact .jubjubPoint xNamed yNamed (grows.member rebuilt) (grows.member opened)
      (grows.member xCheck) (grows.member yCheck)

/-- Operand texts carried by a lowering result. -/
class Texts (α : Type) where
  texts : α → List String

export Texts (texts)

instance : Texts String := ⟨fun text => [text]⟩
instance : Texts (List String) := ⟨id⟩
instance : Texts (String × String) := ⟨fun pair => [pair.1, pair.2]⟩
instance : Texts ByteOperands := ⟨ByteOperands.values⟩
instance : Texts Unit := ⟨fun _ => []⟩
instance : Texts PUnit := ⟨fun _ => []⟩
instance : Texts (Option String) := ⟨Option.toList⟩
instance [Texts α] : Texts (ForInStep α) := ⟨fun step => texts step.value⟩

/-- From a traced state and allocated inputs, `operation` reaches a traced
state, only appends, and returns allocated names. `clean` is a fact the
operation relies on. It may fail only once the output is already rejected. -/
def Advances [Texts α] (clean : Prop) (layout : String → Json) (inputs : List String)
    (operation : StateM LowerState α) : Prop :=
  ∀ state, Traced layout state → Rejected state ∨ clean →
    (∀ text ∈ inputs, Below state.next text) →
    Traced layout (operation.run state).2 ∧ Grows state (operation.run state).2 ∧
      ∀ text ∈ texts (operation.run state).1, Below (operation.run state).2.next text

/-- `operation` has a code whose every successful cache lookup happens in a
traced state between the start and the end. -/
def Covers (clean : Prop) (layout : String → Json) (inputs : List String)
    (operation : StateM LowerState α) : Prop :=
  ∃ code : Code α, code.run = operation ∧
    ∀ state, Traced layout state → Rejected state ∨ clean →
      (∀ text ∈ inputs, Below state.next text) → ∀ here found, code.Finds state here found →
        Traced layout here ∧ Grows state here ∧ Grows here (operation.run state).2

/-- The invariant every lowering operation keeps, at its end and at each cache
hit on the way. -/
def Keeps [Texts α] (clean : Prop) (layout : String → Json) (inputs : List String)
    (operation : StateM LowerState α) : Prop :=
  Advances clean layout inputs operation ∧ Covers clean layout inputs operation

section Rules

variable {layout : String → Json} {inputs : List String} {clean : Prop}

theorem Keeps.at [Texts α] {operation : StateM LowerState α}
    (keeps : Keeps clean layout inputs operation) : Advances clean layout inputs operation :=
  keeps.1

/-- An operation that reads no cache has nothing to cover. -/
theorem Covers.blind {operation : StateM LowerState α} (blind : Blind operation) :
    Covers clean layout inputs operation :=
  ⟨.step operation blind .done, by simp [Code.run], fun _ _ _ _ _ _ found => found.elim⟩

theorem Covers.bindKnown [Texts α] {first : StateM LowerState α}
    {next : α → StateM LowerState β} {fact : α → Prop} (head : Keeps clean layout inputs first)
    (known : ∀ state, Rejected (first.run state).2 ∨ clean →
      Rejected (first.run state).2 ∨ fact (first.run state).1)
    (tail : ∀ value, Covers (fact value) layout (texts value ++ inputs) (next value))
    (more : ∀ value state, Traced layout state → Rejected state ∨ fact value →
      (∀ text ∈ texts value ++ inputs, Below state.next text) →
        Grows state ((next value).run state).2) :
    Covers clean layout inputs (first >>= next) := by
  obtain ⟨moves, code, rfl, covered⟩ := head
  let rest := fun value => (tail value).choose
  have same := fun value => (tail value).choose_spec.1
  have finds := fun value => (tail value).choose_spec.2
  refine ⟨code.bind rest, by rw [Code.run_bind]; exact congrArg _ (funext same), ?_⟩
  intro state traced sound below here found found_
  obtain ⟨middle, grows, names⟩ := moves state traced sound below
  have sound' := known state (sound.imp (·.grows grows) id)
  have below' : ∀ text ∈ texts (code.run.run state).1 ++ inputs,
      Below (code.run.run state).2.next text := fun text member =>
    (List.mem_append.mp member).elim (names text) fun old => (below text old).mono grows.next
  have onward := more _ _ middle sound' below'
  rcases Code.finds_bind.mp found_ with early | late
  · obtain ⟨there, before, after⟩ := covered state traced sound below here found early
    exact ⟨there, before, after.trans onward⟩
  · obtain ⟨there, before, after⟩ := finds _ _ middle sound' below' here found late
    exact ⟨there, grows.trans before, after⟩

theorem Covers.bind [Texts α] {first : StateM LowerState α}
    {next : α → StateM LowerState β} (head : Keeps clean layout inputs first)
    (tail : ∀ value, Covers clean layout (texts value ++ inputs) (next value))
    (more : ∀ value state, Traced layout state → Rejected state ∨ clean →
      (∀ text ∈ texts value ++ inputs, Below state.next text) →
        Grows state ((next value).run state).2) :
    Covers clean layout inputs (first >>= next) :=
  Covers.bindKnown (fact := fun _ => clean) head (fun _ => id) tail more

/-- A lookup of one row, then a step for each answer. -/
theorem Covers.row {key : Zkir.ExpressionKey} {next : Option String → StateM LowerState α}
    (tail : ∀ found, Covers clean layout inputs (next found))
    (more : ∀ state, Traced layout state → Rejected state ∨ clean →
      (∀ text ∈ inputs, Below state.next text) →
        Grows state ((next (state.expressions.lookup key)).run state).2) :
    Covers clean layout inputs (do next ((← get).expressions.lookup key)) := by
  let rest := fun value => (tail value).choose
  have same := fun value => (tail value).choose_spec.1
  have finds := fun value => (tail value).choose_spec.2
  refine ⟨.row key rest, by simp [Code.run, rest, same], ?_⟩
  rintro state traced sound below here found (⟨rfl, _⟩ | later)
  · exact ⟨traced, Grows.refl _, more here traced sound below⟩
  · exact finds _ state traced sound below here found later

/-- Read a helper's own lookup as the first step of a reuse. -/
macro "lookup_shape " name:ident key:term : tactic => `(tactic| (
  funext state
  cases hit : List.lookup $key state.expressions <;>
    simp only [$name:ident, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, hit] <;> rfl))

/-- The usual shape of a reuse: return the cached name, or run `miss`. -/
theorem Covers.cached [Texts α] {key : Zkir.ExpressionKey} {operation miss : StateM LowerState α}
    {found : String → α} (shape : operation = (do
      match (← get).expressions.lookup key with
      | some existing => Pure.pure (found existing)
      | none => miss)) (tail : Covers clean layout inputs miss)
    (moves : Advances clean layout inputs operation) : Covers clean layout inputs operation := by
  have grows := fun state traced sound below => (moves state traced sound below).2.1
  rw [shape] at grows ⊢
  refine Covers.row (next := fun answer => match answer with
    | some existing => Pure.pure (found existing)
    | none => miss) (fun answer => ?_) grows
  cases answer with
  | some _ => exact .blind (blind_pure _)
  | none => exact tail

/-- A lookup of one opened point, then a step for each answer. -/
theorem Covers.point {name : String} {next : Option (String × String) → StateM LowerState α}
    (tail : ∀ found, Covers clean layout inputs (next found))
    (more : ∀ state, Traced layout state → Rejected state ∨ clean →
      (∀ text ∈ inputs, Below state.next text) →
        Grows state ((next (state.pointCoordinates.lookup name)).run state).2) :
    Covers clean layout inputs (do next ((← get).pointCoordinates.lookup name)) := by
  let rest := fun value => (tail value).choose
  have same := fun value => (tail value).choose_spec.1
  have finds := fun value => (tail value).choose_spec.2
  refine ⟨.point name rest, by simp [Code.run, rest, same], ?_⟩
  rintro state traced sound below here found (⟨rfl, _⟩ | later)
  · exact ⟨traced, Grows.refl _, more here traced sound below⟩
  · exact finds _ state traced sound below here found later

/-- Lookups of several rows, then a step for the answers. -/
theorem Covers.rows {keys : List Zkir.ExpressionKey}
    {next : List (Option String) → StateM LowerState α}
    (tail : ∀ found, Covers clean layout inputs (next found))
    (more : ∀ found state, Traced layout state → Rejected state ∨ clean →
      (∀ text ∈ inputs, Below state.next text) → Grows state ((next found).run state).2) :
    Covers clean layout inputs
      (get >>= fun state => next (keys.map fun key => state.expressions.lookup key)) := by
  induction keys generalizing next with
  | nil => exact tail []
  | cons key rest ih =>
    exact Covers.row (next := fun found => get >>= fun state =>
        next (found :: rest.map fun key => state.expressions.lookup key))
      (fun found => ih (next := fun others => next (found :: others)) (fun _ => tail _)
        fun _ => more _) fun state => more _ state

theorem Keeps.weaken [Texts α] {needed : List String} {operation : StateM LowerState α}
    (keeps : Keeps True layout needed operation)
    (subset : ∀ text ∈ needed, text ∈ inputs ∨ ∀ next, Below next text) :
    Keeps clean layout inputs operation := by
  have wider : ∀ {state : LowerState}, (∀ text ∈ inputs, Below state.next text) →
      ∀ text ∈ needed, Below state.next text := fun below text member =>
    (subset text member).elim (below text) (· _)
  obtain ⟨moves, code, same, covered⟩ := keeps
  exact ⟨fun state traced _ below => moves state traced (.inr trivial) (wider below), code, same,
    fun state traced _ below => covered state traced (.inr trivial) (wider below)⟩

theorem Keeps.fewer [Texts α] {needed : List String} {operation : StateM LowerState α}
    (keeps : Keeps clean layout needed operation) (subset : ∀ text ∈ needed, text ∈ inputs) :
    Keeps clean layout inputs operation := by
  obtain ⟨moves, code, same, covered⟩ := keeps
  exact ⟨fun state traced sound below =>
      moves state traced sound fun text member => below text (subset text member), code, same,
    fun state traced sound below =>
      covered state traced sound fun text member => below text (subset text member)⟩

theorem Keeps.pure [Texts α] {value : α} (known : ∀ text ∈ texts value, text ∈ inputs ∨
    ∀ next, Below next text) :
      Keeps clean layout inputs (Pure.pure value : StateM LowerState α) := by
  refine ⟨fun state traced sound below => ⟨traced, Grows.refl _, fun text member => ?_⟩,
    .blind (blind_pure value)⟩
  rcases known text member with given | always
  · exact below text given
  · exact always _

/-- Use a fact the first step establishes unless it rejects. -/
theorem Keeps.bindKnown [Texts α] [Texts β] {first : StateM LowerState α}
    {next : α → StateM LowerState β} {fact : α → Prop} (head : Keeps clean layout inputs first)
    (known : ∀ state, Rejected (first.run state).2 ∨ fact (first.run state).1)
    (tail : ∀ value, Keeps (fact value) layout (texts value ++ inputs) (next value)) :
    Keeps clean layout inputs (first >>= next) := by
  refine ⟨?_, .bindKnown head (fun state _ => known state) (fun value => (tail value).2)
    fun value state traced sound below => ((tail value).at state traced sound below).2.1⟩
  intro state traced sound below
  obtain ⟨middle, grows, names⟩ := head.at state traced sound below
  obtain ⟨final, more, results⟩ := (tail (first.run state).1).at (first.run state).2 middle
    (known state) fun text member => by
      rcases List.mem_append.mp member with new | old
      · exact names text new
      · exact (below text old).mono grows.next
  exact ⟨final, grows.trans more, results⟩

theorem Keeps.bind [Texts α] [Texts β] {first : StateM LowerState α}
    {next : α → StateM LowerState β} (head : Keeps clean layout inputs first)
    (tail : ∀ value, Keeps clean layout (texts value ++ inputs) (next value)) :
    Keeps clean layout inputs (first >>= next) := by
  refine ⟨?_, .bind head (fun value => (tail value).2)
    fun value state traced sound below => ((tail value).at state traced sound below).2.1⟩
  intro state traced sound below
  obtain ⟨middle, grows, known⟩ := head.at state traced sound below
  obtain ⟨final, more, results⟩ := (tail (first.run state).1).at (first.run state).2 middle
    (sound.imp (·.grows grows) id)
    fun text member => by
      rcases List.mem_append.mp member with new | old
      · exact known text new
      · exact (below text old).mono grows.next
  exact ⟨final, grows.trans more, results⟩

theorem Keeps.mapTexts {items : List α} {step : α → StateM LowerState String}
    (each : ∀ item ∈ items, Keeps clean layout inputs (step item)) :
    Keeps clean layout inputs (items.mapM step) := by
  induction items generalizing inputs with
  | nil => rw [List.mapM_nil]; exact Keeps.pure fun _ member => nomatch member
  | cons item rest ih =>
    rw [List.mapM_cons]
    refine Keeps.bind (each item (by simp)) fun value => Keeps.bind (ih fun other member =>
      (each other (List.mem_cons_of_mem _ member)).fewer fun _ held =>
        List.mem_append_right _ held) fun others => Keeps.pure fun text member => .inl ?_
    rcases List.mem_cons.mp member with rfl | old
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
    · exact List.mem_append_left _ old

theorem Keeps.forIn {items : List α} {step : α → PUnit → StateM LowerState (ForInStep PUnit)}
    (each : ∀ item ∈ items, ∀ value, Keeps clean layout inputs (step item value)) :
    Keeps clean layout inputs (ForIn.forIn items PUnit.unit step) := by
  induction items with
  | nil => exact Keeps.pure (by simp [texts])
  | cons item rest ih =>
    rw [List.forIn_cons]
    refine Keeps.bind (each item (by simp) PUnit.unit) fun result => ?_
    cases result with
    | done value => exact Keeps.pure (by simp [texts])
    | yield value =>
      exact (ih fun other member => each other (List.mem_cons_of_mem _ member)).fewer
        fun text member => List.mem_append_right _ member

private theorem mentions_push {state : LowerState} {raw : Json}
    (traced : Traced layout state) {next : Nat} (le : state.next ≤ next)
    (known : ∀ name ∈ mentions raw, Below next name) :
    ∀ found ∈ (state.instructions.push raw).toList, ∀ name ∈ mentions found, Below next name := by
  intro found member name shown
  rw [Array.toList_push] at member
  rcases List.mem_append.mp member with old | new
  · exact (traced.rows found old name shown).mono le
  · rw [List.mem_singleton] at new
    subst new
    exact known name shown

theorem grows_push {before : LowerState} (row : Emitted) {next : Nat} (le : before.next ≤ next)
    {entries : List (Zkir.ExpressionKey × String)}
    {points : List (String × (String × String))} {aliases : List (String × String)}
    {byteAliases : List (String × ByteOperands)}
    (kept : ∀ entry ∈ before.expressions, entry ∈ entries) :
    Grows before {
      next := next
      rows := before.rows.push row
      expressions := entries
      aliases := aliases
      byteAliases := byteAliases
      pointCoordinates := points} :=
  ⟨le, ⟨[row.write], by simp [LowerState.instructions]⟩, kept⟩

theorem _root_.Noctium.Backend.Zkir.Emitted.built (row : Emitted) : Built row.write := by
  cases row <;> exact ⟨_, _, rfl⟩

/-- Append one row and record any justified outputs of it. -/
theorem Traced.extend {state : LowerState} (traced : Traced layout state) (row : Emitted)
    {next : Nat} (le : state.next ≤ next)
    (known : ∀ name ∈ mentions row.write, Below next name)
    (entries : List (Zkir.ExpressionKey × String))
    (justified : ∀ key out, (key, out) ∈ entries →
      Allocated next out ∧ ∀ after : LowerState,
        Grows state after → row.write ∈ after.instructions.toList → Justified layout after key out) :
    Traced layout {state with
      next, rows := state.rows.push row
      expressions := entries ++ state.expressions} := by
  have grows : Grows state {state with
      next, rows := state.rows.push row
      expressions := entries ++ state.expressions} :=
    grows_push row le fun entry member => List.mem_append_right _ member
  have pushed : ∀ {expressions}, ({state with
      next, rows := state.rows.push row, expressions} : LowerState).instructions =
      state.instructions.push row.write := Array.map_push
  have built : Built row.write := row.built
  have here : row.write ∈ ({state with
      next, rows := state.rows.push row
      expressions := entries ++ state.expressions} : LowerState).instructions.toList := by
    rw [pushed]; simp
  constructor
  · rw [pushed]
    exact mentions_push traced le known
  · rcases traced.cache with rejected | cached
    · exact .inl (rejected.grows grows)
    · refine .inr fun key out member => ?_
      rcases List.mem_append.mp member with new | old
      · exact (justified key out new).2 _ grows here
      · exact (cached key out old).grows grows
  · intro key out member
    rcases List.mem_append.mp member with new | old
    · exact (justified key out new).1
    · exact (traced.results key out old).mono le
  · exact fun point x y member => grows.member (traced.coordinates point x y member)
  · exact fun point x y member =>
      ⟨(traced.coordinateNames point x y member).1.mono le,
        (traced.coordinateNames point x y member).2.mono le⟩
  · exact fun name text member => (traced.aliases name text member).mono le
  · exact fun name bytes member text shown =>
        (traced.byteAliases name bytes member text shown).mono le
  · intro found member
    rw [pushed, Array.toList_push] at member
    rcases List.mem_append.mp member with old | new
    · exact traced.built found old
    · exact List.mem_singleton.mp new ▸ built

theorem pushed_row {before after : LowerState} {row : Emitted}
    (same : after.rows = before.rows.push row) : row.write ∈ after.instructions.toList := by
  simp [LowerState.instructions, same]

theorem last_row {rows : Array Json} {raw : Json} : raw ∈ (rows.push raw).toList := by
  simp

theorem keeps_push (row : Emitted)
    (known : ∀ name ∈ mentions row.write, name ∈ inputs ∨ ∀ next, Below next name) :
    Keeps clean layout inputs (modify fun state : LowerState =>
      {state with rows := state.rows.push row}) := by
  refine ⟨?_, .blind fun _ => rfl⟩
  intro state traced sound below
  have named : ∀ name ∈ mentions row.write, Below state.next name := by
    intro name member
    rcases known name member with given | always
    · exact below name given
    · exact always _
  refine ⟨?_, ?_, by simp [texts]⟩
  · exact traced.extend row (Nat.le_refl _) named [] (by simp)
  · exact grows_push _ (Nat.le_refl _) fun entry member => member

theorem keeps_emit (row : Noctium.Zkir.WrittenRow)
    (known : ∀ name ∈ mentions row.write, name ∈ inputs ∨ ∀ next, Below next name) :
    Keeps clean layout inputs (emit row) :=
  keeps_push (.row row) known

theorem keeps_reject (message : String) : Keeps clean layout inputs (rejectLowering message) := by
  refine keeps_push (.refusal message) fun name member => ?_
  change name ∈ ([] : List String) at member
  simp at member

theorem rejects (message : String) (state : LowerState) :
    Rejected ((rejectLowering message).run state).2 :=
  ⟨message, by
    have pushed := state.instructions_push (.refusal message)
    change _ ∈ ({state with rows := state.rows.push (.refusal message)} : LowerState).instructions.toList
    rw [pushed]
    exact last_row⟩

/-- After a rejection no later row needs its key to be right. -/
theorem keeps_rejected [Texts β] {message : String} {next : Unit → StateM LowerState β}
    (tail : Keeps False layout inputs (next ())) :
    Keeps clean layout inputs (rejectLowering message >>= next) :=
  Keeps.bindKnown (fact := fun _ => False) (keeps_reject message)
    (fun state => .inl (rejects message state))
    fun _ => tail.fewer fun _ member => List.mem_append_right _ member

/-- Append one row and record its single output under `key`. -/
theorem Traced.record {state : LowerState} (traced : Traced layout state)
    {key : Zkir.ExpressionKey} (row : Emitted)
    (known : ∀ name ∈ mentions row.write, Below (state.next + 1) name)
    (justified : Rejected state ∨ ∀ after : LowerState, Grows state after →
      row.write ∈ after.instructions.toList → Justified layout after key (freshName state.next)) :
    Traced layout {state with
      next := state.next + 1
      rows := state.rows.push row
      expressions := (key, freshName state.next) :: state.expressions} := by
  have le : state.next ≤ state.next + 1 := Nat.le_succ _
  have fresh := Allocated.fresh (Nat.lt_succ_self state.next)
  rcases justified with rejected | justified
  · have base := traced.extend row le known [] (by simp)
    have grows : Grows state {state with
        next := state.next + 1
        rows := state.rows.push row
        expressions := (key, freshName state.next) :: state.expressions} :=
      grows_push _ le fun entry member => List.mem_cons_of_mem _ member
    exact {
      built := base.built
      rows := base.rows
      cache := .inl (rejected.grows grows)
      results := by
        intro found out member
        rcases List.mem_cons.mp member with same | old
        · cases same; exact fresh
        · exact (traced.results found out old).mono le
      coordinates := base.coordinates
      coordinateNames := base.coordinateNames
      aliases := base.aliases
      byteAliases := base.byteAliases }
  · refine traced.extend row le known [(key, freshName state.next)] ?_
    intro found out member
    cases List.mem_singleton.mp member
    exact ⟨fresh, justified⟩

theorem keeps_cachedRow {key : Zkir.ExpressionKey} {row : String → WrittenRow}
    (names : ∀ out, ∀ name ∈ mentions (row out).write,
      name = out ∨ name ∈ inputs ∨ ∀ next, Below next name)
    (justified : clean → ∀ (after : LowerState) out, Named out →
        (row out).write ∈ after.instructions.toList →
      Justified layout after key out) :
    Keeps clean layout inputs (cachedRow key row) := by
  suffices moves : Advances clean layout inputs (cachedRow key row) by
    refine ⟨moves, .cached (key := key) (found := id) (miss := do
      let output ← fresh
      modify fun state => {state with rows := state.rows.push (.row (row output))}
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      return output) ?_ (.blind fun _ => rfl) moves⟩
    symm
    cached_shape key
  intro state traced sound below
  cases hit : state.expressions.lookup key with
  | some output =>
    rw [cachedRow_hit hit]
    refine ⟨traced, Grows.refl _, fun text member => ?_⟩
    rw [List.mem_singleton.mp member]
    exact (traced.results key output (ScalarValidationMeaning.lookup_member hit)).below
  | none =>
    rw [cachedRow_miss hit]
    refine ⟨traced.record (.row (row _)) ?_ (sound.imp id fun holds after _ here =>
      justified holds after _ ⟨_, rfl⟩ here),
      grows_push _ (Nat.le_succ _) fun entry member => List.mem_cons_of_mem _ member,
      fun text member => ?_⟩
    · intro name member
      rcases names _ name member with rfl | given | always
      · exact Below.fresh (Nat.lt_succ_self _)
      · exact (below name given).mono (Nat.le_succ _)
      · exact always _
    · rw [List.mem_singleton.mp member]
      exact Below.fresh (Nat.lt_succ_self _)

/-- The common case: the key alone gives the row back. -/
theorem keeps_keyRow {key : Zkir.ExpressionKey} {row : String → WrittenRow}
    (simple : compound key = false) (first : position key = 0)
    (reads : clean → ∀ out, keyRow layout key [out] = (row out).write)
    (names : ∀ out, ∀ name ∈ mentions (row out).write,
      name = out ∨ name ∈ inputs ∨ ∀ next, Below next name) :
    Keeps clean layout inputs (cachedRow key row) :=
  keeps_cachedRow names fun holds _ out named here =>
    .row simple (outs := [out]) (by rw [reads holds]; exact (Emitted.row (row out)).built.real)
      (fun _ member => List.mem_singleton.mp member ▸ named) (by simp [first])
      (by rw [reads holds]; exact here)

/-- A whole lowering starts from the empty state. -/
theorem Keeps.run [Texts α] {operation : StateM LowerState α}
    (keeps : Keeps True layout [] operation) : Traced layout (operation.run {}).2 :=
  (keeps.at {} (Traced.empty layout) (.inr trivial) (by simp)).1

end Rules

-- Rules match operations by name, so nothing should unfold this.
attribute [irreducible] Keeps

end Noctium.Verification.ReuseTrace
