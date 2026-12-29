import Noctium.Verification.ReuseCompiled

/-! What a lowering step computes, under any accepted assignment. `Runs` says
that operands reading `values` give a result reading `results`. It holds in both
directions: every accepted output has that result, and every accepted start
extends to an accepted output. -/
namespace Noctium.Verification.ReuseRuns

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseHelpers

open Noctium.Zkir (Atom Digest Gate Lane WrittenRow)
open Noctium.Backend.Zkir.Internal (encodeCachedOutputs encodeFreshOutputs)

/-- Same value for every name the allocator had already handed out. -/
def Extends (next : Nat) (before after : Values) : Prop :=
  ∀ name, Below next name → after name = before name

theorem Extends.reads {next : Nat} {before after : Values} (same : Extends next before after)
    {names : List String} (below : ∀ text ∈ names, Below next text) :
    readTexts after names = readTexts before names :=
  readTexts_congr fun name member => same name (below name member)

theorem reads_cons {assignment : Values} {text : String} {rest : List String}
    {values : List Value} :
    readTexts assignment (text :: rest) = some values ↔ ∃ first others, values = first :: others ∧
      readText assignment text = some first ∧ readTexts assignment rest = some others := by
  unfold readTexts
  rw [List.mapM_cons]
  cases readText assignment text <;> cases List.mapM (readText assignment) rest <;>
    simp [eq_comm]

theorem reads_one {assignment : Values} {text : String} {value : Value} :
    readTexts assignment [text] = some [value] ↔ readText assignment text = some value := by
  rw [reads_cons]
  constructor
  · rintro ⟨_, _, same, first, _⟩
    cases same
    exact first
  · exact fun first => ⟨_, _, rfl, first, rfl⟩

theorem reads_append {assignment : Values} {first second : List String} {values : List Value} :
    readTexts assignment (first ++ second) = some values ↔ ∃ left right, values = left ++ right ∧
      readTexts assignment first = some left ∧ readTexts assignment second = some right := by
  unfold readTexts
  rw [List.mapM_append]
  cases List.mapM (readText assignment) first <;>
    cases List.mapM (readText assignment) second <;> simp [eq_comm]

theorem reads_length {assignment : Values} : ∀ {names : List String} {values : List Value},
    readTexts assignment names = some values → values.length = names.length
  | [], _, given => by cases given; rfl
  | _ :: _, _, given => by
    obtain ⟨_, _, rfl, _, held⟩ := reads_cons.mp given
    exact congrArg (· + 1) (reads_length held)

theorem reads_drop {assignment : Values} (count : Nat) : ∀ {names : List String}
    {values : List Value}, readTexts assignment names = some values →
      readTexts assignment (names.drop count) = some (values.drop count) := by
  induction count with
  | zero => exact fun given => given
  | succ count ih =>
    intro names values given
    cases names with
    | nil => cases given; rfl
    | cons =>
      obtain ⟨_, _, rfl, _, rest⟩ := reads_cons.mp given
      exact ih rest

theorem reads_take {assignment : Values} (count : Nat) : ∀ {names : List String}
    {values : List Value}, readTexts assignment names = some values →
      readTexts assignment (names.take count) = some (values.take count) := by
  induction count with
  | zero => exact fun _ => rfl
  | succ count ih =>
    intro names values given
    cases names with
    | nil => cases given; rfl
    | cons =>
      obtain ⟨_, _, rfl, first, rest⟩ := reads_cons.mp given
      exact reads_cons.mpr ⟨_, _, rfl, first, ih rest⟩

theorem reads_at {assignment : Values} : ∀ {names : List String} {values : List Value}
    {index : Nat}, readTexts assignment names = some values → ∀ (left : index < names.length)
      (right : index < values.length), readText assignment names[index] = some values[index]
  | _ :: _, _, 0, given, _, _ => by
    obtain ⟨_, _, rfl, first, _⟩ := reads_cons.mp given
    exact first
  | _ :: _, _, index + 1, given, left, right => by
    obtain ⟨_, _, rfl, _, rest⟩ := reads_cons.mp given
    exact reads_at rest (by simpa using left) (by simpa using right)

/-- What is known about one step from `state`. -/
structure Run [Texts α] (evaluate : Evaluator) (layout : String → Json) (names : List String)
    (values : List Value) (results : List Value) (fact : α → Prop) (state : LowerState)
    (output : α × LowerState) : Prop where
  traced : Traced layout output.2
  grows : Grows state output.2
  clean : ¬ Rejected output.2
  below : ∀ text ∈ texts output.1, Below output.2.next text
  fact : fact output.1
  /-- No new row is an input, an Impact group or an output. -/
  quiet : ∃ added, output.2.instructions.toList = state.instructions.toList ++ added ∧
    ∀ raw ∈ added, observed raw = false
  /-- Security direction. -/
  sound : ∀ assignment, Accepts evaluate assignment output.2.instructions.toList →
    readTexts assignment names = some values →
      readTexts assignment (texts output.1) = some results
  /-- Completeness direction. -/
  complete : ∀ assignment, Accepts evaluate assignment state.instructions.toList →
    readTexts assignment names = some values → ∃ extended,
      Extends state.next assignment extended ∧
        Accepts evaluate extended output.2.instructions.toList

/-- `operation` turns operands reading `values` into a result reading `results`. -/
def Runs [Texts α] (evaluate : Evaluator) (layout : String → Json) (names : List String)
    (values : List Value) (operation : StateM LowerState α) (results : List Value)
    (fact : α → Prop) : Prop :=
  ∀ state, Traced layout state → ¬ Rejected state → (∀ text ∈ names, Below state.next text) →
    Run evaluate layout names values results fact state (operation.run state)

section Rules

variable {evaluate : Evaluator} {layout : String → Json} {names : List String}
  {values results : List Value}

theorem Runs.pure [Texts α] {value : α} {fact : α → Prop} (holds : fact value)
    (known : ∀ text ∈ texts value, text ∈ names ∨ ∀ next, Below next text)
    (reads : ∀ assignment, readTexts assignment names = some values →
      readTexts assignment (texts value) = some results) :
    Runs evaluate layout names values (Pure.pure value : StateM LowerState α) results fact :=
  fun _ traced clean below => {
    traced, clean
    grows := Grows.refl _
    below := fun text member => (known text member).elim (below text) (· _)
    fact := holds
    quiet := ⟨[], (List.append_nil _).symm, nofun⟩
    sound := fun assignment _ given => reads assignment given
    complete := fun assignment accepted _ => ⟨assignment, fun _ _ => rfl, accepted⟩ }

/-- Run a step, then one on operands chosen from its result and the first ones. -/
theorem Runs.chain [Texts α] [Texts β] {first : StateM LowerState α}
    {next : α → StateM LowerState β} {middle : List Value} {fact : α → Prop} {last : β → Prop}
    (head : Runs evaluate layout names values first middle fact)
    (tail : ∀ value, fact value → ∃ needed given,
      (∀ text ∈ needed, text ∈ texts value ∨ text ∈ names ∨ ∀ next, Below next text) ∧
      (∀ assignment, readTexts assignment (texts value) = some middle →
        readTexts assignment names = some values → readTexts assignment needed = some given) ∧
      Runs evaluate layout needed given (next value) results last) :
    Runs evaluate layout names values (first >>= next) results last := by
  intro state traced clean below
  have one := head _ traced clean below
  obtain ⟨needed, given, known, reads, runs⟩ := tail (first.run state).1 one.fact
  have two := runs (first.run state).2 one.traced one.clean fun text member => by
    rcases known text member with new | old | constant
    · exact one.below text new
    · exact (below text old).mono one.grows.next
    · exact constant _
  have shorter : ∀ {assignment : Values} {before after : LowerState}, Grows before after →
      Accepts evaluate assignment after.instructions.toList →
      Accepts evaluate assignment before.instructions.toList := fun grows accepted raw member =>
    accepted raw (grows.member member)
  refine {
    traced := two.traced
    grows := one.grows.trans two.grows
    clean := two.clean
    below := two.below
    fact := two.fact
    quiet := ?_
    sound := fun assignment accepted held => two.sound assignment accepted
      (reads assignment (one.sound assignment (shorter two.grows accepted) held) held)
    complete := fun assignment accepted held => ?_ }
  · obtain ⟨added, rows, quiet⟩ := one.quiet
    obtain ⟨more, others, silent⟩ := two.quiet
    refine ⟨added ++ more, others.trans (by rw [rows, List.append_assoc]), ?_⟩
    exact fun raw member => (List.mem_append.mp member).elim (quiet raw) (silent raw)
  obtain ⟨extended, same, done⟩ := one.complete assignment accepted held
  have still : readTexts extended names = some values := by rw [same.reads below, held]
  obtain ⟨final, more, done⟩ := two.complete extended done
    (reads extended (one.sound extended done still) still)
  exact ⟨final, fun name known => (more name (known.mono one.grows.next)).trans (same name known),
    done⟩

theorem Runs.bind [Texts α] [Texts β] {first : StateM LowerState α}
    {next : α → StateM LowerState β} {middle : List Value} {fact : α → Prop} {last : β → Prop}
    (head : Runs evaluate layout names values first middle fact)
    (tail : ∀ value, fact value →
      Runs evaluate layout (texts value ++ names) (middle ++ values) (next value) results last) :
    Runs evaluate layout names values (first >>= next) results last := by
  refine head.chain fun value held => ⟨_, _, ?_, fun assignment left right => ?_, tail value held⟩
  · exact fun _ member => (List.mem_append.mp member).imp_right .inl
  · exact reads_append.mpr ⟨_, _, rfl, left, right⟩

/-- `first` can stand for `second`. Start both from one compiler state. Every
accepted execution of `first` gives one of `second` that keeps every value from
before the step and has the same result. -/
def Replaces [Texts α] [Texts β] (evaluate : Evaluator) (layout : String → Json)
    (names : List String) (values : List Value) (first : StateM LowerState α)
    (second : StateM LowerState β) : Prop :=
  ∀ state, Traced layout state → ¬ Rejected state → (∀ text ∈ names, Below state.next text) →
    ∀ assignment, Accepts evaluate assignment (first.run state).2.instructions.toList →
      readTexts assignment names = some values → ∃ extended,
        Extends state.next assignment extended ∧
          Accepts evaluate extended (second.run state).2.instructions.toList ∧
          readTexts extended (texts (second.run state).1) =
            readTexts assignment (texts (first.run state).1)

/-- Two operations with one result replace each other. -/
theorem Runs.replaces [Texts α] [Texts β] {first : StateM LowerState α}
    {second : StateM LowerState β} {fact : α → Prop} {other : β → Prop}
    (left : Runs evaluate layout names values first results fact)
    (right : Runs evaluate layout names values second results other) :
    Replaces evaluate layout names values first second := by
  intro state traced clean below assignment accepted given
  have one := left state traced clean below
  have two := right state traced clean below
  obtain ⟨extended, same, done⟩ := two.complete assignment
    (fun raw member => accepted raw (one.grows.member member)) given
  exact ⟨extended, same, done, by
    rw [two.sound extended done (by rw [same.reads below, given]),
      one.sound assignment accepted given]⟩

/-- Use only some operands. -/
theorem Runs.focus [Texts α] {needed : List String} {given : List Value}
    {operation : StateM LowerState α} {fact : α → Prop}
    (runs : Runs evaluate layout needed given operation results fact)
    (known : ∀ text ∈ needed, text ∈ names ∨ ∀ next, Below next text)
    (reads : ∀ assignment, readTexts assignment names = some values →
      readTexts assignment needed = some given) :
    Runs evaluate layout names values operation results fact := by
  intro state traced clean below
  have run := runs state traced clean fun text member =>
    (known text member).elim (below text) (· _)
  exact {run with
    sound := fun assignment accepted held => run.sound assignment accepted (reads _ held)
    complete := fun assignment accepted held => run.complete assignment accepted (reads _ held) }

/-- Restate the result where the operands force it. -/
theorem Runs.restate [Texts α] {operation : StateM LowerState α} {fact : α → Prop}
    {other : List Value} (runs : Runs evaluate layout names values operation other fact)
    (same : ∀ assignment, readTexts assignment names = some values → other = results) :
    Runs evaluate layout names values operation results fact := by
  intro state traced clean below
  have run := runs state traced clean below
  exact {run with
    sound := fun assignment accepted held => same _ held ▸ run.sound assignment accepted held }

theorem Runs.weaken [Texts α] {operation : StateM LowerState α} {fact other : α → Prop}
    (runs : Runs evaluate layout names values operation results fact)
    (implied : ∀ value, fact value → other value) :
    Runs evaluate layout names values operation results other := fun state traced clean below =>
  {runs state traced clean below with fact := implied _ (runs state traced clean below).fact}

/-- Run one step per item over the same operands. -/
theorem Runs.each {items : List α} {step : α → StateM LowerState String} {result : α → Value}
    (runs : ∀ item ∈ items,
      Runs evaluate layout names values (step item) [result item] fun _ => True) :
    Runs evaluate layout names values (items.mapM step) (items.map result)
      fun found => found.length = items.length := by
  induction items with
  | nil =>
    rw [List.mapM_nil]
    exact Runs.pure rfl (fun _ member => nomatch member) fun _ _ => rfl
  | cons item rest ih =>
    rw [List.mapM_cons]
    refine (runs item (by simp)).chain fun found _ => ⟨found :: names, result item :: values,
      fun text member => ?_, fun assignment left right => ?_, ?_⟩
    · rcases List.mem_cons.mp member with rfl | old
      · exact .inl (List.mem_singleton_self _)
      · exact .inr (.inl old)
    · exact reads_cons.mpr ⟨_, _, rfl, reads_one.mp left, right⟩
    · refine ((ih fun item member => runs item (List.mem_cons_of_mem _ member)).focus
        (fun _ member => .inl (List.mem_cons_of_mem _ member)) fun assignment given => ?_).chain
        fun others length => ⟨found :: others, result item :: rest.map result,
          fun text member => ?_, fun assignment left right => ?_, ?_⟩
      · obtain ⟨_, _, same, _, held⟩ := reads_cons.mp given
        cases same
        exact held
      · rcases List.mem_cons.mp member with rfl | new
        · exact .inr (.inl (by simp))
        · exact .inl new
      · obtain ⟨_, _, same, first, _⟩ := reads_cons.mp right
        cases same
        exact reads_cons.mpr ⟨_, _, rfl, first, left⟩
      · exact Runs.pure (congrArg (· + 1) length) (fun _ member => .inl member) fun _ given => given

/-- A row is not the mark of a rejected source. -/
def Ordinary (raw : Json) : Prop := opcode raw ≠ some "noctium_invalid_lowering"

private theorem clean_push {state : LowerState} (clean : ¬ Rejected state) {row : Emitted}
    (ordinary : Ordinary row.write) {next : Nat} {entries : List (Zkir.ExpressionKey × String)} :
    ¬ Rejected {state with
      next, rows := state.rows.push row, expressions := entries} := by
  rintro ⟨message, member⟩
  change _ ∈ ((state.rows.push row).map Emitted.write).toList at member
  rw [Array.map_push, Array.toList_push] at member
  rcases List.mem_append.mp member with old | new
  · exact clean ⟨message, old⟩
  · refine ordinary ?_
    rw [← List.mem_singleton.mp new]
    unfold opcode instruction
    rw [field_mkObj]
    simp
    rfl

private theorem quiet_push {state : LowerState} {row : Emitted}
    (quiet : observed row.write = false) {next : Nat}
    {expressions : List (Zkir.ExpressionKey × String)} :
    ∃ added, ({state with next, rows := state.rows.push row, expressions} :
      LowerState).instructions.toList = state.instructions.toList ++ added ∧
      ∀ found ∈ added, observed found = false :=
  ⟨[row.write], by simp [LowerState.instructions], fun found member => by rwa [List.mem_singleton.mp member]⟩

/-- The row a key reads back to holds exactly when its outputs have the values
the evaluator gives. -/
private theorem keyed_holds {key : Zkir.ExpressionKey} {outs : List String}
    (real : keyRow layout key outs ≠ Json.null) {assignment : Values} :
    ∃ body, keyBody layout key = some body ∧ body.Plain ∧
      (Holds evaluate assignment (keyRow layout key outs) ↔
        evaluate (parameters (body.row [])) (operands assignment (body.row [])) =
          some ((body.names outs).map assignment)) := by
  cases found : keyBody layout key with
  | none => exact absurd (by simp [keyRow, found]) real
  | some body =>
    obtain ⟨plain, _⟩ := keyBody_plain layout key body found
    refine ⟨body, rfl, plain, ?_⟩
    simp only [keyRow, found]
    unfold Holds
    rw [(plain.unobserved outs).1, body.parameters_row outs [],
      body.operands_row assignment outs [], plain.outputs]
    simp

private theorem grown {before after : LowerState} (grows : Grows before after)
    {assignment : Values} (accepted : Accepts evaluate assignment after.instructions.toList) :
    Accepts evaluate assignment before.instructions.toList :=
  fun raw member => accepted raw (grows.member member)

private theorem single_reads (assignment : Values) (index : Nat) :
    readTexts assignment [freshName index] = some [assignment (freshName index)] := by
  simp [readTexts, ReuseReroute.readText_fresh]

/-- A key outside the grouped families has its one row in the output. -/
theorem simple_row {state : LowerState} {key : Zkir.ExpressionKey} {out : String}
    (simple : compound key = false) (justified : Justified layout state key out) :
    ∃ outs, outs[position key]? = some out ∧
      keyRow layout key outs ∈ state.instructions.toList := by
  cases justified with
  | row _ _ _ slot emitted => exact ⟨_, slot, emitted⟩
  | nativeToBool =>
    have plain : family "native_to_bool" = "native_to_bool" := by decide
    simp [compound, plain] at simple
  | jubjubPoint =>
    have plain : family "from_coordinates_jubjub" = "from_coordinates_jubjub" := by decide
    simp [compound, plain] at simple
  | boolGate =>
    rename_i opcode _ _ _ _ _ _ _
    have parts := tagged opcode "typed_bool" (by decide)
    have tag : "typed_bool" ++ ":" = "typed_bool:" := by decide
    rw [tag] at parts
    simp [compound, parts.1] at simple

/-- One cached row with one output. -/
theorem runs_row {key : Zkir.ExpressionKey} {row : String → WrittenRow} {result : Value}
    (keeps : Keeps True layout names (cachedRow key row))
    (single : compound key = false ∧ position key = 0)
    (reads : ∀ out, keyRow layout key [out] = (row out).write)
    (gives : ∀ assignment out, readTexts assignment names = some values →
      evaluate (parameters (row out).write) (operands assignment (row out).write) = some [result])
    (ordinary : ∀ out, Ordinary (row out).write) (real : ∀ out, (row out).write ≠ Json.null) :
    Runs evaluate layout names values (cachedRow key row) [result] fun _ => True := by
  intro state traced clean below
  obtain ⟨after, grows, known⟩ := keeps.at state traced (.inr trivial) below
  obtain ⟨body, found, plain, _⟩ := keyed_holds (evaluate := evaluate) (outs := [""])
    (assignment := fun _ => .native 0) (by rw [reads]; exact real "")
  have spelled : ∀ out, (row out).write = body.row [out] := fun out => by
    rw [← reads]
    simp [keyRow, found]
  have one : ∀ out, body.names [out] = [out] := fun out => by
    unfold Body.names
    split <;> rfl
  have determined : ∀ (assignment : Values) (outs : List String),
      readTexts assignment names = some values →
      (Holds evaluate assignment (body.row outs) ↔
        (body.names outs).map assignment = [result]) := by
    intro assignment outs given
    have run := gives assignment "" given
    rw [spelled] at run
    unfold Holds
    rw [(plain.unobserved outs).1, body.parameters_row outs [""],
      body.operands_row assignment outs [""], run, plain.outputs]
    simp [eq_comm]
  cases hit : state.expressions.lookup key with
  | some output =>
    have run := cachedRow_hit (row := row) hit
    rw [run] at after grows known ⊢
    refine {
      traced := after, grows, clean, below := known, fact := trivial
      quiet := ⟨[], by simp⟩
      sound := fun assignment accepted given => ?_
      complete := fun assignment accepted _ => ⟨assignment, fun _ _ => rfl, accepted⟩ }
    have member := ScalarValidationMeaning.lookup_member hit
    obtain ⟨index, rfl⟩ := (traced.results key output member).named
    have justified := (traced.cache.resolve_left clean) _ _ member
    show readTexts assignment [freshName index] = _
    rw [single_reads]
    obtain ⟨outs, slot, emitted⟩ := simple_row single.1 justified
    simp only [keyRow, found] at emitted
    have held := (determined assignment _ given).mp (accepted _ emitted)
    rw [single.2] at slot
    cases outs with
    | nil => simp at slot
    | cons first rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at slot
      subst slot
      unfold Body.names at held
      split at held
      · simp only [List.map_cons, List.cons.injEq] at held
        rw [held.1]
      · simpa using held
  | none =>
    have run := cachedRow_miss (row := row) hit
    rw [run] at after grows known ⊢
    have pushed : ∀ {next expressions}, ({state with
        next, rows := state.rows.push (.row (row (freshName state.next))), expressions} :
          LowerState).instructions = state.instructions.push (row (freshName state.next)).write :=
      Array.map_push
    have inside : (row (freshName state.next)).write ∈ ({state with
        next := state.next + 1, rows := state.rows.push (.row (row (freshName state.next)))
        expressions := (key, freshName state.next) :: state.expressions} :
          LowerState).instructions.toList := pushed_row (before := state)
            (row := .row (row (freshName state.next))) rfl
    refine {
      traced := after, grows, below := known, fact := trivial
      clean := clean_push (row := .row (row (freshName state.next))) clean (ordinary _)
      quiet := quiet_push (row := .row (row (freshName state.next))) (by
        rw [Emitted.write, spelled]
        exact (plain.unobserved _).2)
      sound := fun assignment accepted given => ?_
      complete := fun assignment accepted given =>
        ⟨assign assignment (freshName state.next) result, ?_, ?_⟩ }
    · show readTexts assignment [freshName state.next] = _
      have held := accepted _ inside
      rw [spelled, determined _ _ given, one] at held
      rw [single_reads]
      exact congrArg some held
    · exact fun name old => assign_other _ _ (old state.next (Nat.le_refl _))
    · have same : Extends state.next assignment
          (assign assignment (freshName state.next) result) := fun name old =>
        assign_other _ _ (old state.next (Nat.le_refl _))
      intro raw member
      rw [pushed, Array.toList_push] at member
      rcases List.mem_append.mp member with old | new
      · exact (accepted raw old).frame fun name shown => same name (traced.rows raw old name shown)
      · rw [List.mem_singleton.mp new, spelled,
          determined _ _ (by rw [same.reads below, given]), one]
        simp [assign_same]

/-- Read a list one name at a time. -/
theorem reads_list {assignment : Values} : ∀ {found : List String} {results : List Value},
    found.length = results.length →
    (∀ index (left : index < found.length) (right : index < results.length),
      readText assignment found[index] = some results[index]) →
    readTexts assignment found = some results
  | [], [], _, _ => rfl
  | text :: rest, result :: results, length, each => by
    have head := each 0 (by simp) (by simp)
    have tail := reads_list (found := rest) (results := results) (by simpa using length)
      fun index left right => each (index + 1) (by simpa using left) (by simpa using right)
    unfold readTexts at tail ⊢
    simp only [List.getElem_cons_zero] at head
    rw [List.mapM_cons, head, tail]
    rfl

private theorem lookups {expressions : List (Zkir.ExpressionKey × String)} :
    ∀ {keys : List Zkir.ExpressionKey},
      (keys.map fun key => expressions.lookup key).all Option.isSome →
      let found := (keys.map fun key => expressions.lookup key).filterMap id
      found.length = keys.length ∧ ∀ index (left : index < keys.length)
        (right : index < found.length), expressions.lookup keys[index] = some found[index]
  | [], _ => by simp
  | key :: keys, all => by
    rw [List.map_cons, List.all_cons, Bool.and_eq_true] at all
    obtain ⟨out, hit⟩ := Option.isSome_iff_exists.mp all.1
    obtain ⟨length, each⟩ := lookups all.2
    simp only [List.map_cons, hit, List.filterMap_cons, id]
    refine ⟨congrArg (· + 1) length, fun index left right => ?_⟩
    cases index with
    | zero => simpa using hit
    | succ index => simpa using each index (by simpa using left) (by simpa using right)

/-- Give a run of new names their values. -/
private def fill (assignment : Values) (start : Nat) : List Value → Values
  | [] => assignment
  | result :: rest => assign (fill assignment (start + 1) rest) (freshName start) result

private theorem fill_other (assignment : Values) {name : String} : ∀ {results start},
    (∀ index, start ≤ index → name ≠ freshName index) →
      fill assignment start results name = assignment name
  | [], _, _ => rfl
  | _ :: _, _, apart => by
    unfold fill
    rw [assign_other _ _ (apart _ (Nat.le_refl _))]
    exact fill_other _ fun index above => apart index (by omega)

private theorem fill_new (assignment : Values) : ∀ {results : List Value} {start index : Nat}
    (inside : index < results.length),
      fill assignment start results (freshName (start + index)) = results[index]
  | _ :: _, start, 0, _ => assign_same _ _ _
  | _ :: rest, start, index + 1, inside => by
    unfold fill
    have apart : freshName (start + (index + 1)) ≠ freshName start := fun same => by
      have := ScalarInstructionEncoding.fresh_name_injective same
      omega
    rw [assign_other _ _ apart,
      show start + (index + 1) = start + 1 + index by omega]
    exact fill_new _ _

/-- One cached row with a key per output. -/
theorem runs_group {row : List String → WrittenRow} {opcode inputField : String} {value : Json} {keys : List Zkir.ExpressionKey}
    (keeps : Keeps True layout names (encodeCachedOutputs row keys))
    (each : ∀ index (inside : index < keys.length), compound keys[index] = false ∧
      position keys[index] = index ∧ ∀ outs, keyRow layout keys[index] outs =
        instruction opcode [(inputField, value), ("outputs", toJson outs)])
    (shape : ∀ outs, (row outs).write =
      instruction opcode [(inputField, value), ("outputs", toJson outs)])
    (plain : Body.Plain ⟨opcode, [(inputField, value)], true⟩)
    (ordinary : opcode ≠ "noctium_invalid_lowering")
    (width : results.length = keys.length)
    (gives : ∀ assignment (outs : List String), readTexts assignment names = some values →
      evaluate (parameters (instruction opcode [(inputField, value), ("outputs", toJson outs)]))
        (operands assignment
          (instruction opcode [(inputField, value), ("outputs", toJson outs)])) = some results) :
    Runs evaluate layout names values (encodeCachedOutputs row keys) results
      fun outs => outs.length = keys.length := by
  let body : Body := ⟨opcode, [(inputField, value)], true⟩
  have spelled : ∀ outs : List String, instruction opcode
      [(inputField, value), ("outputs", toJson outs)] = body.row outs := fun _ => rfl
  have determined : ∀ (assignment : Values) (outs : List String),
      readTexts assignment names = some values →
      (Holds evaluate assignment (body.row outs) ↔ outs.map assignment = results) := by
    intro assignment outs given
    have run := gives assignment outs given
    rw [spelled] at run
    unfold Holds
    rw [(plain.unobserved outs).1, run, plain.outputs]
    simp [Body.names, eq_comm]
  intro state traced clean below
  obtain ⟨after, grows, known⟩ := keeps.at state traced (.inr trivial) below
  by_cases hit : (keys.map fun key => state.expressions.lookup key).all Option.isSome
  · have run : (encodeCachedOutputs row keys).run state =
        ((keys.map fun key => state.expressions.lookup key).filterMap id, state) := by
      simp only [encodeCachedOutputs, StateT.run_bind, StateT.run_get, pure_bind, hit, ite_true]
      rfl
    rw [run] at after grows known ⊢
    obtain ⟨length, found⟩ := lookups hit
    refine {
      traced := after, grows, clean, below := known, fact := length
      quiet := ⟨[], by simp⟩
      sound := fun assignment accepted given => reads_list (length.trans width.symm) ?_
      complete := fun assignment accepted _ => ⟨assignment, fun _ _ => rfl, accepted⟩ }
    intro index left right
    have inside : index < keys.length := length ▸ left
    have member := ScalarValidationMeaning.lookup_member (found index inside left)
    obtain ⟨name, same⟩ := (traced.results _ _ member).named
    obtain ⟨outs, slot, emitted⟩ := simple_row (each index inside).1
      ((traced.cache.resolve_left clean) _ _ member)
    rw [(each index inside).2.2, spelled] at emitted
    rw [(each index inside).2.1] at slot
    have held := (determined assignment outs given).mp (accepted _ emitted)
    have equal := congrArg (·[index]?) held
    simp only [List.getElem?_map, slot, Option.map_some, List.getElem?_eq_getElem right,
      Option.some.injEq] at equal
    show readText assignment _ = _
    rw [← equal]
    show readText assignment (List.filterMap id _)[index] = some (assignment _)
    rw [same, ReuseReroute.readText_fresh]
  · let outs := (List.range keys.length).map fun index => freshName (state.next + index)
    let raw := Emitted.row (row outs)
    have written : raw.write = instruction opcode [(inputField, value), ("outputs", toJson outs)] :=
      shape outs
    have run : (encodeCachedOutputs row keys).run state = (outs, {state with
        next := state.next + keys.length
        rows := state.rows.push raw
        expressions := keys.zip outs ++ state.expressions}) := by
      simp only [encodeCachedOutputs, StateT.run_bind, StateT.run_get, pure_bind, hit]
      change (encodeFreshOutputs row keys).run state = _
      simp only [encodeFreshOutputs, StateT.run_bind, fresh_names]
      rfl
    rw [run] at after grows known ⊢
    have listed : outs.length = keys.length := by simp [outs]
    refine {
      traced := after, grows, below := known, fact := listed
      clean := clean_push (row := raw) clean ?_
      quiet := quiet_push (row := raw) (by rw [written]; exact (plain.unobserved outs).2)
      sound := fun assignment accepted given => reads_list (listed.trans width.symm) ?_
      complete := fun assignment accepted given => ⟨fill assignment state.next results, ?_, ?_⟩ }
    · show ReuseSemantics.opcode raw.write ≠ _
      rw [written]
      show ReuseSemantics.opcode (body.row outs) ≠ _
      rw [plain.opcode]
      simpa [body] using ordinary
    · intro index left right
      have held := (determined assignment outs given).mp
        (accepted _ (by
          rw [show body.row outs = raw.write from written.symm]
          exact pushed_row (before := state) rfl))
      change index < outs.length at left
      show readText assignment outs[index] = _
      subst held
      simp only [outs, List.getElem_map, ReuseReroute.readText_fresh]
    · exact fun name old => fill_other _ fun index above => old index above
    · have same : Extends state.next assignment (fill assignment state.next results) :=
        fun name old => fill_other _ fun index above => old index above
      intro row member
      change row ∈ ((state.rows.push raw).map Emitted.write).toList at member
      rw [Array.map_push, written, Array.toList_push] at member
      rcases List.mem_append.mp member with old | new
      · exact (accepted row old).frame fun name shown => same name (traced.rows row old name shown)
      · rw [List.mem_singleton.mp new]
        refine (determined _ outs (by rw [same.reads below, given])).mpr ?_
        refine List.ext_getElem (by simp [listed, width]) fun index left right => ?_
        simp only [outs, List.getElem_map, List.getElem_range]
        exact fill_new _ right

end Rules

end Noctium.Verification.ReuseRuns
