import Noctium.Verification.ReuseKeys

/-! The cache only ever points at rows already in the output. `Keeps` carries
that invariant through the lowering monad, along with the fact that nothing
emitted so far mentions a name the allocator can still hand out. -/
namespace Noctium.Verification.ReuseTrace

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys

open_lowering rejectLowering encodeFreshOutputs encodeCachedOutputs

/-- The lowerer marks a rejected source shape with this row. The native
validator refuses it, so no accepted artifact contains one. -/
def Rejected (state : LowerState) : Prop :=
  ∃ message, instruction "noctium_invalid_lowering" [("message", toJson (message : String))] ∈
    state.instructions.toList

theorem instruction_real (op : String) (fields : List (String × Json)) :
    instruction op fields ≠ Json.null := by
  intro equal
  cases equal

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
  | boolGate {opcode left right result out : String} (named : Named result)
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
  | boolGate named gate emitted => exact .boolGate named (grows.member gate) (grows.member emitted)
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
def Keeps [Texts α] (clean : Prop) (layout : String → Json) (inputs : List String)
    (operation : StateM LowerState α) : Prop :=
  ∀ state, Traced layout state → Rejected state ∨ clean →
    (∀ text ∈ inputs, Below state.next text) →
    Traced layout (operation.run state).2 ∧ Grows state (operation.run state).2 ∧
      ∀ text ∈ texts (operation.run state).1, Below (operation.run state).2.next text

section Rules

variable {layout : String → Json} {inputs : List String} {clean : Prop}

theorem Keeps.weaken [Texts α] {needed : List String} {operation : StateM LowerState α}
    (keeps : Keeps True layout needed operation)
    (subset : ∀ text ∈ needed, text ∈ inputs ∨ ∀ next, Below next text) :
    Keeps clean layout inputs operation :=
  fun state traced _ below => keeps state traced (.inr trivial) fun text member =>
    (subset text member).elim (below text) (· _)

theorem Keeps.fewer [Texts α] {needed : List String} {operation : StateM LowerState α}
    (keeps : Keeps clean layout needed operation) (subset : ∀ text ∈ needed, text ∈ inputs) :
    Keeps clean layout inputs operation :=
  fun state traced sound below =>
    keeps state traced sound fun text member => below text (subset text member)

theorem Keeps.pure [Texts α] {value : α} (known : ∀ text ∈ texts value, text ∈ inputs ∨
    ∀ next, Below next text) :
      Keeps clean layout inputs (Pure.pure value : StateM LowerState α) := by
  intro state traced sound below
  refine ⟨traced, Grows.refl _, fun text member => ?_⟩
  rcases known text member with given | always
  · exact below text given
  · exact always _

theorem Keeps.bind [Texts α] [Texts β] {first : StateM LowerState α}
    {next : α → StateM LowerState β} (head : Keeps clean layout inputs first)
    (tail : ∀ value, Keeps clean layout (texts value ++ inputs) (next value)) :
    Keeps clean layout inputs (first >>= next) := by
  intro state traced sound below
  obtain ⟨middle, grows, known⟩ := head state traced sound below
  obtain ⟨final, more, results⟩ := tail (first.run state).1 (first.run state).2 middle
    (sound.imp (·.grows grows) id)
    fun text member => by
      rcases List.mem_append.mp member with new | old
      · exact known text new
      · exact (below text old).mono grows.next
  exact ⟨final, grows.trans more, results⟩

/-- Use a fact the first step establishes unless it rejects. -/
theorem Keeps.bindKnown [Texts α] [Texts β] {first : StateM LowerState α}
    {next : α → StateM LowerState β} {fact : α → Prop} (head : Keeps clean layout inputs first)
    (known : ∀ state, Rejected (first.run state).2 ∨ fact (first.run state).1)
    (tail : ∀ value, Keeps (fact value) layout (texts value ++ inputs) (next value)) :
    Keeps clean layout inputs (first >>= next) := by
  intro state traced sound below
  obtain ⟨middle, grows, names⟩ := head state traced sound below
  obtain ⟨final, more, results⟩ := tail (first.run state).1 (first.run state).2 middle
    (known state) fun text member => by
      rcases List.mem_append.mp member with new | old
      · exact names text new
      · exact (below text old).mono grows.next
  exact ⟨final, grows.trans more, results⟩

theorem Keeps.mapM [Texts β] {items : List α} {step : α → StateM LowerState β}
    (each : ∀ item ∈ items, Keeps clean layout inputs (step item)) :
    ∀ state, Traced layout state → Rejected state ∨ clean →
      (∀ text ∈ inputs, Below state.next text) →
      Traced layout ((items.mapM step).run state).2 ∧ Grows state ((items.mapM step).run state).2 ∧
        ∀ value ∈ ((items.mapM step).run state).1, ∀ text ∈ texts value,
          Below ((items.mapM step).run state).2.next text := by
  induction items with
  | nil =>
    intro state traced _ _
    exact ⟨traced, Grows.refl _, fun value member => absurd member List.not_mem_nil⟩
  | cons item rest ih =>
    intro state traced sound below
    rw [List.mapM_cons]
    obtain ⟨middle, grows, known⟩ := each item (by simp) state traced sound below
    obtain ⟨final, more, others⟩ := ih (fun other member =>
        each other (List.mem_cons_of_mem _ member))
      ((step item).run state).2 middle (sound.imp (·.grows grows) id) fun text member =>
          (below text member).mono grows.next
    refine ⟨final, grows.trans more, fun value member text shown => ?_⟩
    rcases List.mem_cons.mp member with rfl | old
    · exact (known text shown).mono more.next
    · exact others value old text shown

theorem Keeps.mapTexts {items : List α} {step : α → StateM LowerState String}
    (each : ∀ item ∈ items, Keeps clean layout inputs (step item)) :
    Keeps clean layout inputs (items.mapM step) := by
  intro state traced sound below
  obtain ⟨final, grows, known⟩ := Keeps.mapM each state traced sound below
  exact ⟨final, grows, fun text member => known text member text (List.mem_singleton.mpr rfl)⟩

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

theorem grows_push {before : LowerState} (raw : Json) {next : Nat} (le : before.next ≤ next)
    {entries : List (Zkir.ExpressionKey × String)}
    {points : List (String × (String × String))} {aliases : List (String × String)}
    {byteAliases : List (String × ByteOperands)}
    (kept : ∀ entry ∈ before.expressions, entry ∈ entries) :
    Grows before {
      next := next
      instructions := before.instructions.push raw
      expressions := entries
      aliases := aliases
      byteAliases := byteAliases
      pointCoordinates := points} :=
  ⟨le, ⟨[raw], by simp⟩, kept⟩

/-- Append one row and record any justified outputs of it. -/
theorem Traced.extend {state : LowerState} (traced : Traced layout state) (raw : Json)
    {next : Nat} (le : state.next ≤ next) (known : ∀ name ∈ mentions raw, Below next name)
    (entries : List (Zkir.ExpressionKey × String))
    (justified : ∀ key out, (key, out) ∈ entries →
      Allocated next out ∧ ∀ after : LowerState,
        Grows state after → raw ∈ after.instructions.toList → Justified layout after key out) :
    Traced layout {state with
      next, instructions := state.instructions.push raw
      expressions := entries ++ state.expressions} := by
  have grows : Grows state {state with
      next, instructions := state.instructions.push raw
      expressions := entries ++ state.expressions} :=
    grows_push raw le fun entry member => List.mem_append_right _ member
  have here : raw ∈ (state.instructions.push raw).toList := by simp
  constructor
  · exact mentions_push traced le known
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

theorem keeps_emit (op : String) (fields : List (String × Json))
    (known : ∀ name ∈ mentions (instruction op fields), name ∈ inputs ∨ ∀ next, Below next name) :
    Keeps clean layout inputs (emit op fields) := by
  intro state traced sound below
  have named : ∀ name ∈ mentions (instruction op fields), Below state.next name := by
    intro name member
    rcases known name member with given | always
    · exact below name given
    · exact always _
  refine ⟨?_, ?_, by simp [texts]⟩
  · exact traced.extend (instruction op fields) (Nat.le_refl _) named [] (by simp)
  · exact grows_push _ (Nat.le_refl _) fun entry member => member

theorem keeps_reject (message : String) : Keeps clean layout inputs (rejectLowering message) := by
  refine keeps_emit _ _ fun name member => ?_
  change name ∈ ([] : List String) at member
  simp at member

theorem rejects (message : String) (state : LowerState) :
    Rejected ((rejectLowering message).run state).2 :=
  ⟨message, by
    change _ ∈ (state.instructions.push _).toList
    simp⟩

/-- After a rejection no later row needs its key to be right. -/
theorem keeps_rejected [Texts β] {message : String} {next : Unit → StateM LowerState β}
    (tail : Keeps False layout inputs (next ())) :
    Keeps clean layout inputs (rejectLowering message >>= next) :=
  Keeps.bindKnown (fact := fun _ => False) (keeps_reject message)
    (fun state => .inl (rejects message state))
    fun _ => tail.fewer fun _ member => List.mem_append_right _ member

/-- Append one row and record its single output under `key`. -/
theorem Traced.record {state : LowerState} (traced : Traced layout state)
    {key : Zkir.ExpressionKey} {raw : Json}
    (known : ∀ name ∈ mentions raw, Below (state.next + 1) name)
    (justified : Rejected state ∨ ∀ after : LowerState, Grows state after →
      raw ∈ after.instructions.toList → Justified layout after key (freshName state.next)) :
    Traced layout {state with
      next := state.next + 1
      instructions := state.instructions.push raw
      expressions := (key, freshName state.next) :: state.expressions} := by
  have le : state.next ≤ state.next + 1 := Nat.le_succ _
  have fresh := Allocated.fresh (Nat.lt_succ_self state.next)
  rcases justified with rejected | justified
  · have base := traced.extend raw le known [] (by simp)
    have grows : Grows state {state with
        next := state.next + 1
        instructions := state.instructions.push raw
        expressions := (key, freshName state.next) :: state.expressions} :=
      grows_push _ le fun entry member => List.mem_cons_of_mem _ member
    exact {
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
  · refine traced.extend raw le known [(key, freshName state.next)] ?_
    intro found out member
    cases List.mem_singleton.mp member
    exact ⟨fresh, justified⟩

theorem keeps_cachedRow {key : Zkir.ExpressionKey} {row : String → Json}
    (names : ∀ out, ∀ name ∈ mentions (row out),
      name = out ∨ name ∈ inputs ∨ ∀ next, Below next name)
    (justified : clean → ∀ (after : LowerState) out, Named out →
        row out ∈ after.instructions.toList →
      Justified layout after key out) :
    Keeps clean layout inputs (cachedRow key row) := by
  intro state traced sound below
  cases hit : state.expressions.lookup key with
  | some output =>
    rw [cachedRow_hit hit]
    refine ⟨traced, Grows.refl _, fun text member => ?_⟩
    rw [List.mem_singleton.mp member]
    exact (traced.results key output (ScalarValidationMeaning.lookup_member hit)).below
  | none =>
    rw [cachedRow_miss hit]
    refine ⟨traced.record ?_ (sound.imp id fun holds after _ here =>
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
theorem keeps_keyRow {key : Zkir.ExpressionKey} {row : String → Json}
    (simple : compound key = false) (first : position key = 0)
    (reads : clean → ∀ out, keyRow layout key [out] = row out)
    (names : ∀ out, ∀ name ∈ mentions (row out),
      name = out ∨ name ∈ inputs ∨ ∀ next, Below next name)
    (real : ∀ out, row out ≠ Json.null := by exact fun _ => instruction_real _ _) :
    Keeps clean layout inputs (cachedRow key row) :=
  keeps_cachedRow names fun holds _ out named here =>
    .row simple (outs := [out]) (by rw [reads holds]; exact real out)
      (fun _ member => List.mem_singleton.mp member ▸ named) (by simp [first])
      (by rw [reads holds]; exact here)

end Rules

-- Rules match operations by name, so nothing should unfold this.
attribute [irreducible] Keeps

end Noctium.Verification.ReuseTrace
