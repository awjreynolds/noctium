import Noctium.Verification.ReuseSteps

/-! The steps where a lowering with reuse and one without differ: a cached row,
a cached group of results, an opened point and a select between equal names. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers
open Noctium.Zkir (WrittenRow)

variable {layout : String → Json} {start : LowerState → Prop} {context : Pairs → LowerState → Prop}

/-- What the shared side gains from a step the trace covers. -/
theorem advance [Texts α] {clean : Prop} {inputs : List String} {operation : StateM LowerState α}
    (keeps : Keeps clean layout inputs operation) {one two : LowerState} {pairs : Pairs}
    (traced : Traced layout one) (matched : Matched layout pairs one two)
    (sound : Rejected one ∨ clean)
    (linked : ∀ text ∈ inputs, ∃ other, Linked pairs text other) :
    Traced layout (operation.run one).2 ∧ Grows one (operation.run one).2 :=
  have moved := keeps.at one traced sound fun text member =>
    have ⟨_, link⟩ := linked text member
    (link.below matched).1
  ⟨moved.1, moved.2.1⟩

abbrev push (row : Emitted) : StateM LowerState Unit :=
  modify fun state => {state with rows := state.rows.push row}

theorem Twin.pushed {first second : Emitted}
    (linked : ∀ pairs state, context pairs state → Mirror pairs first.write second.write) :
    Twin layout start context (push first) (push second) := by
  intro one two pairs _ traced matched holds
  have mirror := linked _ _ (holds pairs one (List.Subset.refl _) (.refl _))
  refine ⟨pairs, List.Subset.refl _, ?_⟩
  have grows : Grows one ((push first).run one).2 :=
    grows_push _ (Nat.le_refl _) fun _ member => member
  have after : Traced layout ((push first).run one).2 :=
    traced.extend first (Nat.le_refl _) (fun name shown =>
      have ⟨_, link⟩ := mirror.names.1 name shown
      (link.below matched).1) [] (by simp)
  have left : ((push first).run one).2.instructions = one.instructions.push first.write :=
    Array.map_push
  have right : ((push second).run two).2.instructions = two.instructions.push second.write :=
    Array.map_push
  refine ⟨after, grows, matched.move (List.Subset.refl _) grows matched.left matched.right
    matched.single ?_ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ _ => .inl) (.inr fun behaves => ?_), trivial⟩
  · intro raw member name shown
    rw [right, Array.toList_push] at member
    rcases List.mem_append.mp member with old | new
    · exact matched.names raw old name shown
    · rw [List.mem_singleton.mp new] at shown
      obtain ⟨_, link⟩ := mirror.names.2 name shown
      exact (link.below matched).2
  · rw [left, right, Array.toList_push, Array.toList_push]
    exact behaves.emit mirror

theorem Mirror.written {pairs : Pairs} {first second : WrittenRow} (same : second.name = first.name)
    (linked : Each (FieldLinked pairs) first.fields second.fields) :
    Mirror pairs first.write second.write := by
  show Mirror pairs (instruction first.name first.fields) (instruction second.name second.fields)
  rw [same]
  exact .row linked

theorem Twin.emitted {first second : WrittenRow}
    (linked : ∀ pairs state, context pairs state →
      Each (FieldLinked pairs) first.fields second.fields)
    (same : second.name = first.name := by rfl) :
    Twin layout start context (Zkir.emit first) (Zkir.emit second) :=
  Twin.pushed (first := .row first) (second := .row second) fun pairs state held =>
    Mirror.written same (linked pairs state held)

theorem Matched.next_plain {pairs : Pairs} {one two : LowerState}
    (matched : Matched layout pairs one two) :
    ∀ pair ∈ pairs, pair.1 ≠ one.next ∧ pair.2 ≠ two.next := fun pair member =>
  ⟨Nat.ne_of_lt (matched.left pair member), Nat.ne_of_lt (matched.right pair member)⟩

theorem Matched.single_next {pairs : Pairs} {one two : LowerState}
    (matched : Matched layout pairs one two) {left : Nat} :
    (((left, two.next) :: pairs).map Prod.snd).Nodup := by
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun member => ?_, matched.single⟩
  obtain ⟨pair, inside, same⟩ := List.mem_map.mp member
  exact Nat.ne_of_lt (matched.right pair inside) same

theorem Matched.single_more {pairs made : Pairs} {one two : LowerState}
    (matched : Matched layout pairs one two) (nodup : (made.map Prod.snd).Nodup)
    (new : ∀ pair ∈ made, two.next ≤ pair.2) : ((made ++ pairs).map Prod.snd).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨nodup, matched.single, fun first inside second member same => ?_⟩
  obtain ⟨one, here, rfl⟩ := List.mem_map.mp inside
  obtain ⟨other, there, rfl⟩ := List.mem_map.mp member
  exact absurd (new one here) (by rw [same]; exact Nat.not_le.mpr (matched.right other there))

/-- Both sides take one new name. -/
theorem Twin.named : Twin layout start context fresh Zkir.fresh := by
  intro one two pairs _ traced matched _
  have grows : Grows one (fresh.run one).2 :=
    ⟨Nat.le_succ _, ⟨[], (List.append_nil _).symm⟩, fun _ member => member⟩
  have after := (keeps_fresh (clean := True) (layout := layout) (inputs := [])).at one traced
    (.inr trivial) (by simp)
  refine ⟨(one.next, two.next) :: pairs, List.subset_cons_self _ _, after.1, grows,
    matched.move (List.subset_cons_self _ _) grows ?_ ?_ matched.single_next ?_ ⟨rfl, rfl⟩
      ⟨rfl, rfl⟩ (fun _ _ => .inl) (.inr fun behaves => ?_), .fresh (List.mem_cons_self ..)⟩
  · intro pair member
    show _ < one.next + 1
    rcases List.mem_cons.mp member with rfl | old
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (matched.left pair old)
  · intro pair member
    show _ < two.next + 1
    rcases List.mem_cons.mp member with rfl | old
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (matched.right pair old)
  · exact fun raw member name shown => (matched.names raw member name shown).mono (Nat.le_succ _)
  · exact behaves.fresh matched.next_plain
      (fun raw member name shown => traced.rows raw member name shown _ (Nat.le_refl _))
      (matched.unused (Nat.le_refl _))

/-- Only the side without reuse emits a row. The other side already holds its
results under the first names in `made`. -/
theorem Matched.copied {pairs made : Pairs} {one two : LowerState} {row : Emitted} {next : Nat}
    (matched : Matched layout pairs one two) (left : ∀ pair ∈ made, pair.1 < one.next)
    (right : ∀ pair ∈ made, two.next ≤ pair.2 ∧ pair.2 < next) (le : two.next ≤ next)
    (nodup : (made.map Prod.snd).Nodup)
    (names : ∀ name ∈ mentions row.write, Below next name)
    (quiet : isInput row.write = false ∧ observed row.write = false)
    (outs : outputs row.write = made.map fun pair => freshName pair.2)
    (again : Rejected one ∨ Recomputes pairs made one.instructions.toList row.write)
    (expressions : List (Zkir.ExpressionKey × String))
    (points : List (String × (String × String))) :
    Matched layout (made ++ pairs) one {two with
      next := next, rows := two.rows.push row, expressions := expressions
      pointCoordinates := points} := by
  refine matched.move (List.subset_append_right _ _) (.refl _) ?_ ?_
    (matched.single_more nodup fun pair member => (right pair member).1) ?_ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (fun _ _ => .inl) (again.imp id fun again behaves => ?_)
  · exact fun pair member => (List.mem_append.mp member).elim (left pair) (matched.left pair)
  · exact fun pair member => (List.mem_append.mp member).elim (fun new => (right pair new).2)
      fun old => Nat.lt_of_lt_of_le (matched.right pair old) le
  · intro found member name shown
    have pushed := Array.map_push (f := Emitted.write) (as := two.rows) (x := row)
    change found ∈ ((two.rows.push row).map Emitted.write).toList at member
    rw [pushed, Array.toList_push] at member
    rcases List.mem_append.mp member with old | new
    · exact (matched.names found old name shown).mono le
    · rw [List.mem_singleton.mp new] at shown
      exact names name shown
  · show Behaves _ _ ((two.rows.push row).map Emitted.write).toList
    rw [Array.map_push, Array.toList_push]
    exact behaves.copy quiet outs nodup
      (fun pair old new inside => Nat.ne_of_lt
        (Nat.lt_of_lt_of_le (matched.right pair old) (right new inside).1))
      (fun new inside => matched.unused (right new inside).1) again

/-- The names two sides take when each takes `count` of them. -/
def taken (left right count : Nat) : Pairs :=
  (List.range count).map fun index => (left + index, right + index)

theorem taken_member {left right count : Nat} {pair : Nat × Nat} :
    pair ∈ taken left right count ↔ ∃ index < count, pair = (left + index, right + index) := by
  simp [taken, eq_comm]

theorem taken_nodup (left right count : Nat) : ((taken left right count).map Prod.snd).Nodup := by
  simp only [taken, List.map_map, Function.comp_def]
  exact List.nodup_range.map (fun index => right + index)
    fun _ _ different same => different (Nat.add_left_cancel same)

theorem Behaves.taken {pairs : Pairs} {shared apart : List Json} (behaves : Behaves pairs shared apart)
    {left right : Nat} (plain : ∀ pair ∈ pairs, pair.1 < left ∧ pair.2 < right)
    (first : ∀ index, left ≤ index → Unused index shared)
    (second : ∀ index, right ≤ index → Unused index apart) :
    ∀ count, Behaves (taken left right count ++ pairs) shared apart
  | 0 => behaves
  | count + 1 => by
    refine ((behaves.taken plain first second count).fresh (left := left + count)
      (right := right + count) (fun pair member => ?_) (first _ (Nat.le_add_right ..))
        (second _ (Nat.le_add_right ..))).fewer fun pair member => ?_
    · rcases List.mem_append.mp member with new | old
      · obtain ⟨index, inside, rfl⟩ := taken_member.mp new
        exact ⟨by simp; omega, by simp; omega⟩
      · have := plain pair old
        exact ⟨by omega, by omega⟩
    · rcases List.mem_append.mp member with new | old
      · obtain ⟨index, inside, rfl⟩ := taken_member.mp new
        rcases Nat.lt_succ_iff_lt_or_eq.mp inside with before | rfl
        · exact List.mem_cons_of_mem _ (List.mem_append_left _
            (taken_member.mpr ⟨index, before, rfl⟩))
        · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ old)

/-- Both sides take one new name and emit one row. -/
theorem Matched.both {pairs : Pairs} {one two later : LowerState} {first second : Emitted}
    (matched : Matched layout pairs one two) (traced : Traced layout one) (grows : Grows one later)
    (state : later.next = one.next + 1 ∧ later.rows = one.rows.push first ∧
      later.aliases = one.aliases ∧ later.byteAliases = one.byteAliases)
    (mirror : Mirror ((one.next, two.next) :: pairs) first.write second.write)
    (entries : ∀ key out, (key, out) ∈ later.expressions →
      (key, out) ∈ one.expressions ∨ Sized layout later key out)
    (expressions : List (Zkir.ExpressionKey × String))
    (points : List (String × (String × String))) :
    Matched layout ((one.next, two.next) :: pairs) later {two with
      next := two.next + 1, rows := two.rows.push second
      expressions := expressions, pointCoordinates := points} := by
  obtain ⟨next, rows, aliases, byteAliases⟩ := state
  refine matched.move (List.subset_cons_self _ _) grows ?_ ?_ matched.single_next ?_
    ⟨aliases, byteAliases⟩ ⟨rfl, rfl⟩
    entries (.inr fun behaves => ?_)
  · rw [next]
    exact fun pair member => (List.mem_cons.mp member).elim (fun same => same ▸ Nat.lt_succ_self _)
      fun old => Nat.lt_succ_of_lt (matched.left pair old)
  · exact fun pair member => (List.mem_cons.mp member).elim (fun same => same ▸ Nat.lt_succ_self _)
      fun old => Nat.lt_succ_of_lt (matched.right pair old)
  · intro raw member name shown
    change raw ∈ ((two.rows.push second).map Emitted.write).toList at member
    rw [Array.map_push, Array.toList_push] at member
    rcases List.mem_append.mp member with old | new
    · exact (matched.names raw old name shown).mono (Nat.le_succ _)
    · rw [List.mem_singleton.mp new] at shown
      obtain ⟨_, ⟨rfl, plain⟩ | ⟨pair, inside, _, rfl⟩⟩ := mirror.names.2 name shown
      · exact fun index _ same => plain ⟨index, same⟩
      · rcases List.mem_cons.mp inside with rfl | old
        · exact .fresh (Nat.lt_succ_self _)
        · exact .fresh (Nat.lt_succ_of_lt (matched.right pair old))
  · have left : later.instructions = one.instructions.push first.write := by
      simp only [LowerState.instructions, rows, Array.map_push]
    show Behaves _ _ ((two.rows.push second).map Emitted.write).toList
    rw [left, Array.map_push, Array.toList_push, Array.toList_push]
    exact (behaves.fresh matched.next_plain
      (fun raw member name shown => traced.rows raw member name shown _ (Nat.le_refl _))
      (matched.unused (Nat.le_refl _))).emit mirror

theorem freeRow_run (key : Zkir.ExpressionKey) (row : String → WrittenRow) (state : LowerState) :
    (ReuseFree.cachedRow key row).run state = (freshName state.next, {state with
      next := state.next + 1
      rows := state.rows.push (.row (row (freshName state.next)))
      expressions := [(key, freshName state.next)]}) := rfl

/-- A row found in the cache gives what the emitted row computes. -/
theorem sized_computes {pairs : Pairs} {name : String} {number : Option Nat}
    {first second : List String} (linked : Each (Linked pairs) first second)
    (literal : family name = "load_constant" → first = second) {rows : List Json}
    {outs : List String} (row : keyRow layout (name, first, number) outs ∈ rows)
    (real : keyRow layout (name, first, number) outs ≠ Json.null) (others : List String)
    {evaluate : Evaluator} {one two : Values} (accepted : Accepts evaluate one rows)
    (fits : Fits pairs one two) :
    evaluate (parameters (keyRow layout (name, second, number) others))
        (operands two (keyRow layout (name, second, number) others)) =
      some ((outputs (keyRow layout (name, first, number) outs)).map one) := by
  cases found : keyBody layout (name, first, number) with
  | none => simp [keyRow, found] at real
  | some body =>
    have computes := keyRow_computes linked literal found fits outs others
    rw [← computes.1, ← computes.2]
    refine (accepted _ row).resolve_left ?_
    have plain := (keyBody_plain layout _ body found).1
    simp [keyRow, found, (plain.unobserved outs).1]

theorem keyRow_outputs {layout : String → Json} {key : Zkir.ExpressionKey} (out : String)
    (real : keyRow layout key [out] ≠ Json.null) : outputs (keyRow layout key [out]) = [out] ∧
      isInput (keyRow layout key [out]) = false ∧ observed (keyRow layout key [out]) = false := by
  cases found : keyBody layout key with
  | none => simp [keyRow, found] at real
  | some body =>
    have plain := (keyBody_plain layout _ body found).1
    simp only [keyRow, found]
    refine ⟨?_, plain.unobserved _⟩
    rw [plain.outputs]
    unfold Body.names
    split <;> rfl

theorem below_pair {pairs : Pairs} {one two : LowerState} (matched : Matched layout pairs one two)
    {raw : Json} {next : Nat} (le : two.next ≤ next) {more : Pairs}
    (new : ∀ pair ∈ more, pair ∈ pairs ∨ pair.2 < next)
    (linked : ∀ name ∈ mentions raw, ∃ other, Linked more other name) :
    ∀ name ∈ mentions raw, Below next name := fun name shown => by
  obtain ⟨_, ⟨rfl, plain⟩ | ⟨pair, member, _, rfl⟩⟩ := linked name shown
  · exact fun index _ same => plain ⟨index, same⟩
  · exact .fresh ((new pair member).elim
      (fun old => Nat.lt_of_lt_of_le (matched.right pair old) le) id)

/-- The outputs of one spelled out row, and that it shows nothing. -/
def Plainly (raw : Json) (outs : List String) : Prop :=
  outputs raw = outs ∧ isInput raw = false ∧ observed raw = false

/-- Read off the outputs of a spelled out row. -/
macro "plain_row" : tactic => `(tactic| (
  intros
  refine ⟨?_, ?_, ?_⟩
  · simp [Zkir.Binary.row, Zkir.Unary.row, Noctium.Zkir.Row.write, Noctium.Zkir.Row.name,
      Noctium.Zkir.Row.fields, outputs, instruction, field_mkObj, texts_string, texts_list]
  all_goals simp [Zkir.Binary.row, Zkir.Unary.row, Noctium.Zkir.Row.write,
    Noctium.Zkir.Row.name, Noctium.Zkir.Row.fields, isInput, observed, opcode, instruction,
    Noctium.Zkir.Digest.opcode, field_mkObj, toJson]))

/-- The shared side may return a cached name. The other side emits the row again. -/
theorem Twin.cached {clean : Prop} {name : String} {number : Option Nat}
    {first second : List String} {fields others : String → WrittenRow}
    (single : compound (name, first, number) = false ∧ position (name, first, number) = 0)
    (lone : width (name, first, number) = 1)
    (keeps : Keeps clean layout first
      (cachedRow (name, first, number) fields))
    (reads : clean → ∀ out, keyRow layout (name, first, number) [out] = (fields out).write)
    (again : clean → ∀ out,
      keyRow layout (name, second, number) [out] = (others out).write)
    (known : ∀ pairs state, context pairs state → (Rejected state ∨ clean) ∧
      (clean → family name = "load_constant" → first = second) ∧
      Each (Linked pairs) first second ∧ ∀ more, pairs ⊆ more → ∀ out other,
        Linked more out other → Each (FieldLinked more) (fields out).fields (others other).fields)
    (plain : ∀ out, Plainly (others out).write [out] := by plain_row)
    (same : ∀ out other, (others other).name = (fields out).name := by intros; rfl) :
    Twin layout start context (cachedRow (name, first, number) fields)
      (ReuseFree.cachedRow (name, second, number) others) := by
  intro one two pairs _ traced matched holds
  obtain ⟨sound, literal, linked, row⟩ := known _ _ (holds pairs one (List.Subset.refl _) (.refl _))
  obtain ⟨after, grows⟩ := advance keeps traced matched sound fun text member =>
    have ⟨other, _, link⟩ := linked.partner member
    ⟨other, link⟩
  rw [freeRow_run]
  cases hit : one.expressions.lookup (name, first, number) with
  | some out =>
    rw [cachedRow_hit hit] at after grows ⊢
    have member := ScalarValidationMeaning.lookup_member hit
    obtain ⟨index, inside, rfl⟩ := traced.results _ _ member
    let made : Pairs := [(index, two.next)]
    have here : (index, two.next) ∈ made ++ pairs := by simp [made]
    have mirror : Mirror (made ++ pairs) (Emitted.row (fields (freshName index))).write
        (Emitted.row (others (freshName two.next))).write :=
      Mirror.written (same _ _) (row _ (List.subset_append_right made _) _ _ (.fresh here))
    refine ⟨made ++ pairs, List.subset_append_right _ _, after, grows,
      matched.copied (made := made) (next := two.next + 1) (by simpa [made] using inside)
      (by simp [made]) (Nat.le_succ _) (by simp [made])
      (below_pair matched (Nat.le_succ _) (more := made ++ pairs) (fun pair member => ?_)
        mirror.names.2) (plain _).2 (plain (freshName two.next)).1 ?_ _ _, .fresh here⟩
    · rcases List.mem_append.mp member with new | old
      · rw [List.mem_singleton.mp new]; exact .inr (Nat.lt_succ_self _)
      · exact .inl old
    refine (matched.sized _ _ member).elim .inl fun sized => sound.imp_right fun clean => ?_
    obtain ⟨outs, count, place, held⟩ := sized single.1
    rw [lone] at count
    obtain ⟨found, rfl⟩ := List.length_eq_one_iff.mp count
    rw [single.2] at place
    cases Option.some.inj place
    have real : keyRow layout (name, first, number) [freshName index] ≠ Json.null := by
      rw [reads clean]
      exact (Emitted.row (fields _)).built.real
    intro evaluate _ left right accepted fits
    have spelled : (Emitted.row (others (freshName two.next))).write = _ :=
      (again clean _).symm
    rw [spelled, sized_computes linked (literal clean) held real _ accepted fits,
      (keyRow_outputs _ real).1]
    rfl
  | none =>
    rw [cachedRow_miss hit] at after grows ⊢
    have here : (one.next, two.next) ∈ (one.next, two.next) :: pairs := List.mem_cons_self ..
    have mirror : Mirror ((one.next, two.next) :: pairs)
        (Emitted.row (fields (freshName one.next))).write
        (Emitted.row (others (freshName two.next))).write :=
      Mirror.written (same _ _) (row _ (List.subset_cons_self _ _) _ _ (.fresh here))
    refine ⟨(one.next, two.next) :: pairs, List.subset_cons_self _ _, after, grows,
      matched.both traced grows ⟨rfl, rfl, rfl, rfl⟩ mirror (fun key out member => ?_) _ _,
        .fresh here⟩
    rcases List.mem_cons.mp member with same | old
    · cases same
      refine .inr (sound.imp (·.grows grows) fun clean _ =>
        ⟨[freshName one.next], lone.symm, by rw [single.2]; rfl, ?_⟩)
      rw [reads clean]
      have pushed := one.instructions_push (.row (fields (freshName one.next)))
      show _ ∈ ((one.rows.push _).map Emitted.write).toList
      rw [Array.map_push]
      exact last_row
    · exact .inl old

open Noctium.Backend.Zkir.Internal (encodeCachedOutputs encodeFreshOutputs)

theorem free_group (row : List String → Noctium.Zkir.WrittenRow) (keys : List Zkir.ExpressionKey)
    (some_ : 0 < keys.length) :
    ReuseFree.encodeCachedOutputs row keys =
      ReuseFree.encodeFreshOutputs row keys := by
  funext state
  have none : (keys.map fun key => (ReuseStrip.noEntries state).lookup key).all Option.isSome =
      false := by
    cases keys with
    | nil => simp at some_
    | cons => rfl
  simp only [ReuseFree.encodeCachedOutputs, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, none]
  rfl

private theorem filterMap_same {items : List α} {step other : α → Option β}
    (same : ∀ item ∈ items, step item = other item) :
    items.filterMap step = items.filterMap other := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    rw [List.filterMap_cons, List.filterMap_cons, same item (by simp),
      ih fun found member => same found (List.mem_cons_of_mem _ member)]

/-- What a group of keys must satisfy: each key reads back to the one row. -/
def Grouped (layout : String → Json) (name opcode field : String) (value : Json)
    (texts : List String) (count : Nat) : Prop :=
  ∀ index < count, compound (name, texts, some index) = false ∧
    position (name, texts, some index) = index ∧ width (name, texts, some index) = count ∧
      ∀ outs, keyRow layout (name, texts, some index) outs =
        instruction opcode [(field, value), ("outputs", toJson outs)]

/-- The shared side may return a whole cached group of results. -/
theorem Twin.grouped {firstRow secondRow : List String → Noctium.Zkir.WrittenRow}
    {name opcode field : String} {value other : Json}
    {first second : List String} {count : Nat} (some_ : 0 < count)
    (grouped : Grouped layout name opcode field value first count)
    (again : Grouped layout name opcode field other second count)
    (firstShape : ∀ outs, (firstRow outs).write =
      instruction opcode [(field, value), ("outputs", toJson outs)])
    (secondShape : ∀ outs, (secondRow outs).write =
      instruction opcode [(field, other), ("outputs", toJson outs)])
    (keeps : Keeps True layout first (encodeCachedOutputs firstRow
      ((List.range count).map fun index => (name, first, some index))))
    (known : ∀ pairs state, context pairs state → Each (Linked pairs) first second ∧
      ∀ more, pairs ⊆ more → FieldLinked more (field, value) (field, other))
    (ordinary : family name ≠ "load_constant")
    (plain : ∀ (value : Json) (outs : List String),
      Plainly (instruction opcode [(field, value), ("outputs", toJson outs)]) outs := by plain_row) :
    Twin layout start context
      (encodeCachedOutputs firstRow
        ((List.range count).map fun index => (name, first, some index)))
      (ReuseFree.encodeCachedOutputs secondRow
        ((List.range count).map fun index => (name, second, some index))) := by
  intro one two pairs _ traced matched holds
  obtain ⟨linked, row⟩ := known _ _ (holds pairs one (List.Subset.refl _) (.refl _))
  obtain ⟨after, grows⟩ := advance keeps traced matched (.inr trivial) fun text member =>
    have ⟨partner, _, link⟩ := linked.partner member
    ⟨partner, link⟩
  rw [free_group _ _ (by simpa using some_), ReuseFree.fresh_run]
  simp only [List.length_map, List.length_range]
  let others := (List.range count).map fun index => freshName (two.next + index)
  have spelled : (Emitted.row (secondRow others)).write =
      instruction opcode [(field, other), ("outputs", toJson others)] := secondShape _
  let keys := (List.range count).map fun index => ((name, first, some index) : Zkir.ExpressionKey)
  by_cases hit : (keys.map fun key => one.expressions.lookup key).all Option.isSome
  · have found : ∀ index < count, ∃ old < one.next,
        one.expressions.lookup (name, first, some index) = some (freshName old) := by
      intro index inside
      have present := List.all_eq_true.mp hit (one.expressions.lookup (name, first, some index))
        (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_range.mpr inside)))
      obtain ⟨out, held⟩ := Option.isSome_iff_exists.mp present
      obtain ⟨old, before, rfl⟩ := traced.results _ _ (ScalarValidationMeaning.lookup_member held)
      exact ⟨old, before, held⟩
    let old : Nat → Nat := fun index => if inside : index < count then (found index inside).choose else 0
    have olds : ∀ index < count, old index < one.next ∧
        one.expressions.lookup (name, first, some index) = some (freshName (old index)) := by
      intro index inside
      simp only [old, inside, dite_true]
      exact (found index inside).choose_spec
    let made : Pairs := (List.range count).map fun index => (old index, two.next + index)
    have run : (encodeCachedOutputs firstRow keys).run one =
        ((List.range count).map fun index => freshName (old index), one) := by
      simp only [encodeCachedOutputs, StateT.run_bind, StateT.run_get, pure_bind, hit, ite_true]
      show ((keys.map fun key => one.expressions.lookup key).filterMap id, one) = _
      congr 1
      simp only [keys, List.map_map, List.filterMap_map]
      rw [← List.filterMap_eq_map]
      exact filterMap_same fun index member => (olds index (List.mem_range.mp member)).2
    have paired : Each (Linked (made ++ pairs))
        ((List.range count).map fun index => freshName (old index))
        ((List.range count).map fun index => freshName (two.next + index)) :=
      .of_map fun index member => .fresh (List.mem_append_left _ (List.mem_map_of_mem member))
    have mirror : Mirror (made ++ pairs) (instruction opcode [(field, value), ("outputs", toJson
        ((List.range count).map fun index => freshName (old index)))])
        (Emitted.row (secondRow others)).write := by
      rw [spelled]
      exact Mirror.row (op := opcode) (Each.cons (row _ (List.subset_append_right made _))
        (.cons (FieldLinked.list (name := "outputs") paired) .nil))
    have silent : Plainly (Emitted.row (secondRow others)).write others := by
      rw [spelled]
      exact plain _ _
    rw [run] at after grows ⊢
    refine ⟨made ++ pairs, List.subset_append_right _ _, after, grows,
      matched.copied (fun pair member => ?_) (fun pair member => ?_) (Nat.le_add_right ..) ?_
        (below_pair matched (Nat.le_add_right ..) (more := made ++ pairs) (fun pair member => ?_)
          mirror.names.2) silent.2 ?_ (Classical.or_iff_not_imp_left.mpr fun clean => ?_) _ _,
        paired⟩
    · obtain ⟨index, inside, rfl⟩ := List.mem_map.mp member
      exact (olds index (List.mem_range.mp inside)).1
    · obtain ⟨index, inside, rfl⟩ := List.mem_map.mp member
      have := List.mem_range.mp inside
      exact ⟨Nat.le_add_right .., by simp; omega⟩
    · simp only [made, List.map_map, Function.comp_def]
      exact List.nodup_range.map (fun index => two.next + index)
        fun _ _ different same => different (Nat.add_left_cancel same)
    · rcases List.mem_append.mp member with new | old
      · obtain ⟨index, inside, rfl⟩ := List.mem_map.mp new
        have := List.mem_range.mp inside
        exact .inr (by simp; omega)
      · exact .inl old
    · rw [silent.1]
      simp [made, others]
    · intro evaluate _ left right accepted fits
      have computes : ∀ index < count, ∃ outs : List String, outs.length = count ∧
          outs[index]? = some (freshName (old index)) ∧
          evaluate (parameters (instruction opcode [(field, other), ("outputs", toJson
              ((List.range count).map fun index => freshName (two.next + index)))]))
            (operands right (instruction opcode [(field, other), ("outputs", toJson
              ((List.range count).map fun index => freshName (two.next + index)))])) =
              some (outs.map left) := by
        intro index inside
        obtain ⟨simple, place, size, reads⟩ := grouped index inside
        obtain ⟨outs, length, held, emitted⟩ := (matched.sized _ _
          (ScalarValidationMeaning.lookup_member (olds index inside).2)).resolve_left clean simple
        rw [size] at length
        rw [place] at held
        refine ⟨outs, length, held, ?_⟩
        rw [← (again index inside).2.2.2, sized_computes linked
          (fun constant => absurd constant ordinary) emitted
          (by rw [reads]; exact instruction_real _ _) _ accepted fits]
        rw [reads, (plain _ _).1]
      obtain ⟨outs, length, _, first⟩ := computes 0 some_
      rw [spelled, first]
      congr 1
      refine List.ext_getElem? fun index => ?_
      by_cases inside : index < count
      · obtain ⟨others, _, held, second⟩ := computes index inside
        rw [Option.some.inj (first.symm.trans second), List.getElem?_map, held]
        simp [made, inside]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [made]; omega)]
  · have run : (encodeCachedOutputs firstRow keys).run one =
        (encodeFreshOutputs firstRow keys).run one := by
      simp only [encodeCachedOutputs, StateT.run_bind, StateT.run_get, pure_bind, hit]
      rfl
    rw [run, fresh_run] at after grows ⊢
    simp only [keys, List.length_map, List.length_range] at after grows ⊢
    let more := taken one.next two.next count ++ pairs
    have paired : Each (Linked more)
        ((List.range count).map fun index => freshName (one.next + index))
        ((List.range count).map fun index => freshName (two.next + index)) :=
      .of_map fun index member => .fresh (List.mem_append_left _
        (taken_member.mpr ⟨index, List.mem_range.mp member, rfl⟩))
    have mirror : Mirror more (Emitted.row (firstRow
        ((List.range count).map fun index => freshName (one.next + index)))).write
        (Emitted.row (secondRow others)).write := by
      rw [spelled, Emitted.write, firstShape]
      exact Mirror.row (op := opcode) (Each.cons (row more (List.subset_append_right _ _))
        (.cons (FieldLinked.list (name := "outputs") paired) .nil))
    refine ⟨more, List.subset_append_right _ _, after, grows, matched.move
      (List.subset_append_right _ _) grows (fun pair member => ?_) (fun pair member => ?_)
      (matched.single_more (taken_nodup ..) fun pair member => ?_) ?_ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun key out member => ?_) (.inr fun behaves => ?_), paired⟩
    · rcases List.mem_append.mp member with new | old
      · obtain ⟨index, inside, rfl⟩ := taken_member.mp new
        exact Nat.add_lt_add_left inside _
      · exact Nat.lt_add_right _ (matched.left pair old)
    · rcases List.mem_append.mp member with new | old
      · obtain ⟨index, inside, rfl⟩ := taken_member.mp new
        exact Nat.add_lt_add_left inside _
      · exact Nat.lt_add_right _ (matched.right pair old)
    · obtain ⟨index, _, rfl⟩ := taken_member.mp member
      exact Nat.le_add_right ..
    · intro raw member name shown
      change raw ∈ ((two.rows.push _).map Emitted.write).toList at member
      rw [Array.map_push, Array.toList_push] at member
      rcases List.mem_append.mp member with old | new
      · exact (matched.names raw old name shown).mono (Nat.le_add_right ..)
      · rw [List.mem_singleton.mp new] at shown
        refine below_pair matched (Nat.le_add_right ..) (more := more) (fun pair member => ?_)
          mirror.names.2 name shown
        rcases List.mem_append.mp member with new | old
        · obtain ⟨index, inside, rfl⟩ := taken_member.mp new
          exact .inr (Nat.add_lt_add_left inside _)
        · exact .inl old
    · rcases List.mem_append.mp member with new | old
      · refine .inr (.inr fun _ => ⟨(List.range count).map fun index =>
          freshName (one.next + index), ?_⟩)
        rw [List.zip_map', List.mem_map] at new
        obtain ⟨index, member, same⟩ := new
        have inside := List.mem_range.mp member
        cases same
        obtain ⟨_, place, size, reads⟩ := grouped index inside
        refine ⟨by simp [size], by rw [place]; simp [inside], ?_⟩
        rw [reads, ← firstShape]
        exact pushed_row (before := one) (row := .row (firstRow _)) rfl
      · exact .inl old
    · show Behaves _ ((one.rows.push _).map Emitted.write).toList
        ((two.rows.push _).map Emitted.write).toList
      rw [Array.map_push, Array.map_push, Array.toList_push, Array.toList_push]
      exact (behaves.taken (fun pair member => ⟨matched.left pair member, matched.right pair member⟩)
        (fun index new raw member name shown => traced.rows raw member name shown _ new)
        (fun index new => matched.unused new) count).emit mirror

end Noctium.Verification.ReuseTwin
