import Noctium.Verification.ReuseCopies

/-! Undoing one shared use adds a second copy of a row already present and
points later operands at the copy. Both programs accept the same assignments
and show the same inputs, transcript and returned values, for any evaluator. -/
namespace Noctium.Verification.ReuseReroute

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys

/-- Elementwise relation of two lists. -/
inductive Each (related : α → β → Prop) : List α → List β → Prop
  | nil : Each related [] []
  | cons {first : α} {second : β} {firsts : List α} {seconds : List β}
      (head : related first second) (tail : Each related firsts seconds) :
      Each related (first :: firsts) (second :: seconds)

theorem Each.refl {related : α → α → Prop} (same : ∀ item, related item item) :
    ∀ items, Each related items items
  | [] => .nil
  | _ :: rest => .cons (same _) (Each.refl same rest)

theorem fresh_not_constant (index : Nat) : (freshName index).startsWith "0x" = false := by
  have front : (freshName index).startsWith "%" = true := by
    apply String.startsWith_string_iff.mpr
    have shape : (freshName index).toList = '%' :: 'v' :: (toString index).toList := by
      simp only [freshName, String.toList_append]
      rfl
    rw [shape]
    exact ⟨_, rfl⟩
  exact NativeRelationJson.reference_not_immediate front

theorem readText_fresh (values : Values) (index : Nat) :
    readText values (freshName index) = some (values (freshName index)) := by
  unfold readText
  rw [fresh_not_constant]
  simp

/-- Both names of every pair hold one value. -/
def Agree (pairs : List (Nat × Nat)) (values : Values) : Prop :=
  ∀ pair ∈ pairs, values (freshName pair.1) = values (freshName pair.2)

/-- One row with some operands replaced. The new ones read the same values
wherever `agree` holds. The operation, its constants and its outputs stay as
they are. -/
structure ReroutedBy (agree : Values → Prop) (before after : Json) : Prop where
  parameters : parameters before = parameters after
  outputs : outputs before = outputs after
  operands : ∀ values, agree values → operands values before = operands values after

/-- One row with some operands moved from an old name to its paired new name. -/
abbrev Rerouted (pairs : List (Nat × Nat)) : Json → Json → Prop := ReroutedBy (Agree pairs)

theorem ReroutedBy.refl (agree : Values → Prop) (raw : Json) : ReroutedBy agree raw raw :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Rerouted.refl (pairs : List (Nat × Nat)) (raw : Json) : Rerouted pairs raw raw :=
  ReroutedBy.refl _ raw

section Renaming

/-- Every field that can hold operands. -/
def operandLabels : List String := ["a", "b", "bit", "val", "vals", "input", "inputs", "bytes",
  "point", "scalar", "native", "cond", "guard"]

/-- One operand, replaced by one that reads the same value wherever `agree` holds. -/
def Moved (agree : Values → Prop) (before after : String) : Prop :=
  ∀ values, agree values → readText values before = readText values after

/-- A name moves to the one it is paired with. -/
theorem Moved.pair {pairs : List (Nat × Nat)} {pair : Nat × Nat} (member : pair ∈ pairs) :
    Moved (Agree pairs) (freshName pair.1) (freshName pair.2) := fun values agree => by
  rw [readText_fresh, readText_fresh, agree pair member]

/-- One field of a row. Only operand fields may move. -/
def FieldMoved (agree : Values → Prop) (before after : String × Json) : Prop :=
  before = after ∨ before.1 = after.1 ∧ before.1 ∈ operandLabels ∧ ∃ old new,
    texts before.2 = some old ∧ texts after.2 = some new ∧ Each (Moved agree) old new

variable {agree : Values → Prop} {values : Values}

private theorem moved_texts (holds : agree values) {before after : List String}
    (moved : Each (Moved agree) before after) :
    readTexts values before = readTexts values after := by
  unfold readTexts
  induction moved with
  | nil => rfl
  | cons head _ ih => rw [List.mapM_cons, List.mapM_cons, head values holds, ih]

private def pick (name : String) (entry : String × Json) : Option Json :=
  if entry.1 = name then some entry.2 else none

private theorem last_cons (entry : String × Json) (fields : List (String × Json)) (name : String) :
    (entry :: fields).reverse.findSome? (pick name) =
      (fields.reverse.findSome? (pick name)).or (pick name entry) := by
  rw [List.reverse_cons, List.findSome?_append]
  congr 1
  rw [List.findSome?_cons, List.findSome?_nil]
  split <;> simp_all

/-- What a renaming can do to one looked up field. -/
private def Reads (agree : Values → Prop) (name : String) (before after : Option Json) : Prop :=
  before = after ∨ name ∈ operandLabels ∧ ∃ first second old new, before = some first ∧
    after = some second ∧ texts first = some old ∧ texts second = some new ∧
    Each (Moved agree) old new

private theorem reads_found {before after : List (String × Json)}
    (moved : Each (FieldMoved agree) before after) (name : String) :
    Reads agree name (before.reverse.findSome? (pick name))
      (after.reverse.findSome? (pick name)) := by
  induction moved with
  | nil => exact .inl rfl
  | @cons first second firsts seconds head _ ih =>
    rw [last_cons, last_cons]
    rcases ih with same | ⟨operand, _, _, old, new, left, right, rest⟩
    · rw [same]
      cases seconds.reverse.findSome? (pick name) with
      | some value => exact .inl rfl
      | none =>
        simp only [Option.none_or]
        rcases head with rfl | ⟨label, operand, old, new, left, right, each⟩
        · exact .inl rfl
        · unfold pick
          by_cases here : first.1 = name
          · rw [ite_eq_left here, ite_eq_left (label ▸ here)]
            exact .inr ⟨here ▸ operand, _, _, old, new, rfl, rfl, left, right, each⟩
          · rw [ite_eq_right here, ite_eq_right (label ▸ here)]
            exact .inl rfl
    · rw [left, right]
      exact .inr ⟨operand, _, _, old, new, rfl, rfl, rest⟩

private theorem field_moved {op : String} {before after : List (String × Json)}
    (moved : Each (FieldMoved agree) before after) (name : String) :
    Reads agree name (field (instruction op before) name) (field (instruction op after) name) := by
  unfold instruction
  rw [field_mkObj, field_mkObj]
  exact reads_found (.cons (.inl rfl) moved) name

/-- Renaming operand texts inside a row is a rerouting. -/
theorem ReroutedBy.row {op : String} {before after : List (String × Json)}
    (moved : Each (FieldMoved agree) before after) :
    ReroutedBy agree (instruction op before) (instruction op after) := by
  have fixed : ∀ name, name ∉ operandLabels →
      field (instruction op before) name = field (instruction op after) name := fun name plain =>
    (field_moved moved name).resolve_right fun other => plain other.1
  refine ⟨?_, ?_, fun values holds => ?_⟩
  · simp only [ReuseSemantics.parameters, Parameters.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fixed _ (by decide)
  · unfold ReuseSemantics.outputs
    rw [fixed "output" (by decide), fixed "outputs" (by decide)]
  · have reads : ∀ name, readField values (instruction op before) name =
        readField values (instruction op after) name := by
      intro name
      unfold readField
      rcases field_moved (op := op) moved name with same |
        ⟨_, _, _, _, _, left, right, one, two, each⟩
      · rw [same]
      · simp only [left, right, Option.bind_some, one, two]
        exact moved_texts holds each
    simp only [ReuseSemantics.operands, reads]

end Renaming

section Step

variable {evaluate : Evaluator} {agree : Values → Prop} {values : Values}

private theorem opcode_parameters {before after : Json}
    (same : parameters before = parameters after) : opcode before = opcode after := by
  have op : field before "op" = field after "op" := congrArg Parameters.op same
  unfold opcode
  rw [op]

theorem ReroutedBy.holds {before after : Json} (moved : ReroutedBy agree before after)
    (holds : agree values) : Holds evaluate values before ↔ Holds evaluate values after := by
  unfold Holds isInput
  rw [opcode_parameters moved.parameters, moved.parameters, moved.outputs, moved.operands _ holds]

private theorem accepts_cons {raw : Json} {rows : List Json} :
    Accepts evaluate values (raw :: rows) ↔
      Holds evaluate values raw ∧ Accepts evaluate values rows := by
  simp [Accepts]

theorem rerouted_accepts {before after : List Json} (moved : Each (ReroutedBy agree) before after)
    (holds : agree values) :
    Accepts evaluate values before ↔ Accepts evaluate values after := by
  induction moved with
  | nil => exact Iff.rfl
  | cons head _ ih => rw [accepts_cons, accepts_cons, head.holds holds, ih]

theorem rerouted_observations {before after : List Json}
    (moved : Each (ReroutedBy agree) before after) (holds : agree values) :
    observations values before = observations values after := by
  induction moved with
  | nil => rfl
  | @cons first second _ _ head _ ih =>
    have same : observed first = observed second := by
      unfold observed isInput
      rw [opcode_parameters head.parameters]
    unfold observations at ih ⊢
    rw [List.filter_cons, List.filter_cons, same]
    split
    · rw [List.map_cons, List.map_cons, ih, head.parameters, head.outputs, head.operands _ holds]
    · exact ih

/-- `apart` has one more copy of a row than `shared`, under new names, and later
rows may read the copy in place of the original. -/
structure Unshared (shared apart : List Json) : Prop where
  intro ::
  split : ∃ (before after later : List Json) (body : Body) (olds news : List Nat),
    shared = before ++ after ∧
    apart = before ++ body.row (news.map freshName) :: later ∧
    body.Plain ∧ (body.plural = false → olds.length = 1) ∧ olds.length = news.length ∧
    news.Nodup ∧ body.row (olds.map freshName) ∈ before ∧
    (∀ raw ∈ shared, ∀ new ∈ news, freshName new ∉ mentions raw) ∧
    Each (Rerouted (olds.zip news)) after later

/-- Two copies of one row are present, and later rows switch between them. -/
structure Switched (shared apart : List Json) : Prop where
  intro ::
  split : ∃ (before after later : List Json) (body : Body) (olds news : List Nat),
    shared = before ++ after ∧ apart = before ++ later ∧
    body.Plain ∧ (body.plural = false → olds.length = 1) ∧ olds.length = news.length ∧
    body.row (olds.map freshName) ∈ before ∧ body.row (news.map freshName) ∈ before ∧
    Each (Rerouted (olds.zip news)) after later

/-- A check already present is repeated. Checks define no name. -/
structure Repeated (shared apart : List Json) : Prop where
  intro ::
  split : ∃ (before after : List Json) (raw : Json),
    shared = before ++ after ∧ apart = before ++ raw :: after ∧ raw ∈ before ∧
      observed raw = false

/-- Any number of shared uses undone. -/
inductive Unshares : List Json → List Json → Prop
  | refl (rows : List Json) : Unshares rows rows
  | step {first second third : List Json} (one : Unshared first second)
      (rest : Unshares second third) : Unshares first third
  | switch {first second third : List Json} (one : Switched first second)
      (rest : Unshares second third) : Unshares first third
  | again {first second third : List Json} (one : Repeated first second)
      (rest : Unshares second third) : Unshares first third

/-- Give each new name the value of the old one it is paired with. -/
def copyTo (values : Values) : List (Nat × Nat) → Values
  | [] => values
  | (old, new) :: rest => assign (copyTo values rest) (freshName new) (values (freshName old))

private theorem copyTo_other {name : String} :
    ∀ {pairs : List (Nat × Nat)}, (∀ pair ∈ pairs, name ≠ freshName pair.2) →
      copyTo values pairs name = values name
  | [], _ => rfl
  | pair :: rest, apart => by
    unfold copyTo
    rw [assign_other _ _ (apart pair (by simp)),
      copyTo_other fun other member => apart other (List.mem_cons_of_mem _ member)]

private theorem copyTo_new : ∀ {olds news : List Nat}, news.Nodup →
    ∀ pair ∈ olds.zip news, copyTo values (olds.zip news) (freshName pair.2) =
      values (freshName pair.1)
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | old :: olds, new :: news, nodup => by
    intro pair member
    rw [List.zip_cons_cons] at member ⊢
    unfold copyTo
    rcases List.mem_cons.mp member with rfl | inside
    · exact assign_same _ _ _
    · have second := (List.of_mem_zip inside).2
      have different : freshName pair.2 ≠ freshName new := fun equal => by
        rw [ScalarInstructionEncoding.fresh_name_injective equal] at second
        exact (List.nodup_cons.mp nodup).1 second
      rw [assign_other _ _ different]
      exact copyTo_new (List.nodup_cons.mp nodup).2 pair inside

private theorem zip_values (values : Values) : ∀ {olds news : List Nat},
    olds.length = news.length → (Agree (olds.zip news) values ↔
      (olds.map freshName).map values = (news.map freshName).map values)
  | [], [], _ => by simp [Agree]
  | old :: olds, new :: news, length => by
    have rest := zip_values values (olds := olds) (news := news) (by simpa using length)
    simp only [List.map_cons, List.cons.injEq, ← rest]
    simp [Agree]

private theorem filled_names {body : Body} {names : List String}
    (single : body.plural = false → names.length = 1) : body.names names = names := by
  unfold Body.names
  cases plural : body.plural with
  | true => rfl
  | false =>
    obtain ⟨name, rfl⟩ := List.length_eq_one_iff.mp (single plural)
    rfl

/-- Two rows of one operation over the same operands define equal values. -/
theorem copy_agrees {body : Body} (plain : body.Plain) {outs others : List String}
    (first : Holds evaluate values (body.row outs))
    (second : Holds evaluate values (body.row others)) :
    (body.names outs).map values = (body.names others).map values := by
  have run := first.resolve_left (by simp [(plain.unobserved outs).1])
  have again := second.resolve_left (by simp [(plain.unobserved others).1])
  rw [body.parameters_row outs others, body.operands_row values outs others, again] at run
  simpa [plain.outputs] using run.symm

theorem observations_append (first second : List Json) :
    observations values (first ++ second) =
      observations values first ++ observations values second := by
  simp [observations]

/-- What a program shows depends only on the names its rows mention. -/
theorem observations_frame {before after : Values} {rows : List Json}
    (same : ∀ raw ∈ rows, ∀ name ∈ mentions raw, after name = before name) :
    observations after rows = observations before rows := by
  unfold observations
  refine List.map_congr_left fun raw member => ?_
  have inside := same raw (List.mem_filter.mp member).1
  rw [operands_congr inside, outputs_congr inside]

private theorem observations_copy {body : Body} (plain : body.Plain) (names : List String)
    (rows : List Json) : observations values (body.row names :: rows) =
      observations values rows := by
  unfold observations
  rw [List.filter_cons, (plain.unobserved names).2]
  rfl

/-- Security direction. An accepted shared program has an accepted unshared
one. Only allocator names change, so inputs and everything shown are equal. -/
theorem Unshared.forward {shared apart : List Json} (step : Unshared shared apart)
    (accepted : Accepts evaluate values shared) :
    ∃ extended, Accepts evaluate extended apart ∧
      (∀ name, ¬ Named name → extended name = values name) ∧
      observations extended apart = observations values shared := by
  obtain ⟨before, after, later, body, olds, news, rfl, rfl, plain, single, length, nodup, copied,
    unused, moved⟩ := step.split
  have frame : ∀ raw ∈ before ++ after, ∀ name ∈ mentions raw,
      copyTo values (olds.zip news) name = values name := fun raw member name shown =>
    copyTo_other fun pair inside equal =>
      unused raw member pair.2 (List.of_mem_zip inside).2 (equal ▸ shown)
  have oldNames := filled_names (names := olds.map freshName) (by simpa using single)
  have newNames := filled_names (names := news.map freshName) (by simpa [← length] using single)
  have agree : Agree (olds.zip news) (copyTo values (olds.zip news)) := fun pair inside => by
    rw [copyTo_new nodup pair inside]
    refine frame _ (List.mem_append_left _ copied) _ (List.mem_append_left _ ?_)
    rw [plain.outputs, oldNames]
    exact List.mem_map_of_mem (List.of_mem_zip inside).1
  have held := accepted.frame frame
  obtain ⟨early, late⟩ := Accepts.append.mp held
  refine ⟨_, Accepts.append.mpr ⟨early,
      accepts_cons.mpr ⟨?_, (rerouted_accepts moved agree).mp late⟩⟩,
    fun name plainName => copyTo_other fun pair _ equal => plainName ⟨_, equal⟩, ?_⟩
  · have original := (early _ copied).resolve_left (by simp [(plain.unobserved _).1])
    refine .inr ?_
    rw [body.parameters_row _ (olds.map freshName), body.operands_row _ _ (olds.map freshName),
      original, plain.outputs, plain.outputs, oldNames, newNames, (zip_values _ length).mp agree]
  · rw [observations_append, observations_copy plain, ← rerouted_observations moved agree,
      ← observations_append, observations_frame frame]

/-- Completeness direction. The same assignment satisfies the shared program. -/
theorem Unshared.backward {shared apart : List Json} (step : Unshared shared apart)
    (accepted : Accepts evaluate values apart) :
    Accepts evaluate values shared ∧
      observations values shared = observations values apart := by
  obtain ⟨before, after, later, body, olds, news, rfl, rfl, plain, single, length, _, copied, _,
    moved⟩ := step.split
  obtain ⟨early, rest⟩ := Accepts.append.mp accepted
  obtain ⟨copy, late⟩ := accepts_cons.mp rest
  have agree : Agree (olds.zip news) values := by
    have same := copy_agrees plain (early _ copied) copy
    rw [filled_names (by simpa using single),
      filled_names (by simpa [← length] using single)] at same
    exact (zip_values _ length).mpr same
  exact ⟨Accepts.append.mpr ⟨early, (rerouted_accepts moved agree).mpr late⟩, by
    rw [observations_append, observations_append, observations_copy plain,
      rerouted_observations moved agree]⟩

/-- Both copies hold the same values, so either reading is accepted. -/
theorem Switched.same {shared apart : List Json} (step : Switched shared apart) :
    (Accepts evaluate values shared ↔ Accepts evaluate values apart) ∧
      (Accepts evaluate values shared →
        observations values apart = observations values shared) := by
  obtain ⟨before, after, later, body, olds, news, rfl, rfl, plain, single, length, first, second,
    moved⟩ := step.split
  have agree : Accepts evaluate values before → Agree (olds.zip news) values := fun early => by
    have same := copy_agrees plain (early _ first) (early _ second)
    rw [filled_names (by simpa using single),
      filled_names (by simpa [← length] using single)] at same
    exact (zip_values _ length).mpr same
  constructor
  · rw [Accepts.append, Accepts.append]
    exact and_congr_right fun early => rerouted_accepts moved (agree early)
  · intro accepted
    rw [observations_append, observations_append,
      rerouted_observations moved (agree (Accepts.append.mp accepted).1)]

/-- Repeating a check changes nothing. -/
theorem Repeated.same {shared apart : List Json} (step : Repeated shared apart) :
    (Accepts evaluate values shared ↔ Accepts evaluate values apart) ∧
      observations values apart = observations values shared := by
  obtain ⟨before, after, raw, rfl, rfl, present, quiet⟩ := step.split
  constructor
  · rw [Accepts.append, Accepts.append, accepts_cons]
    exact ⟨fun held => ⟨held.1, held.1 raw present, held.2⟩, fun held => ⟨held.1, held.2.2⟩⟩
  · simp [observations, quiet]

theorem Unshares.trans {first second third : List Json} (left : Unshares first second)
    (right : Unshares second third) : Unshares first third := by
  induction left with
  | refl => exact right
  | step one _ ih => exact .step one (ih right)
  | switch one _ ih => exact .switch one (ih right)
  | again one _ ih => exact .again one (ih right)

theorem Unshares.forward {shared apart : List Json} (steps : Unshares shared apart)
    (accepted : Accepts evaluate values shared) :
    ∃ extended, Accepts evaluate extended apart ∧
      (∀ name, ¬ Named name → extended name = values name) ∧
      observations extended apart = observations values shared := by
  induction steps generalizing values with
  | refl => exact ⟨values, accepted, fun _ _ => rfl, rfl⟩
  | step one _ ih =>
    obtain ⟨middle, held, same, shown⟩ := one.forward accepted
    obtain ⟨final, last, others, seen⟩ := ih held
    exact ⟨final, last, fun name plain => (others name plain).trans (same name plain),
      seen.trans shown⟩
  | switch one _ ih =>
    obtain ⟨final, last, others, seen⟩ := ih (one.same.1.mp accepted)
    exact ⟨final, last, others, seen.trans (one.same.2 accepted)⟩
  | again one _ ih =>
    obtain ⟨final, last, others, seen⟩ := ih (one.same.1.mp accepted)
    exact ⟨final, last, others, seen.trans (one.same (evaluate := evaluate)).2⟩

theorem Unshares.backward {shared apart : List Json} (steps : Unshares shared apart)
    (accepted : Accepts evaluate values apart) :
    Accepts evaluate values shared ∧
      observations values shared = observations values apart := by
  induction steps with
  | refl => exact ⟨accepted, rfl⟩
  | step one _ ih =>
    obtain ⟨held, shown⟩ := ih accepted
    obtain ⟨first, seen⟩ := one.backward held
    exact ⟨first, seen.trans shown⟩
  | switch one _ ih =>
    obtain ⟨held, shown⟩ := ih accepted
    exact ⟨one.same.1.mpr held, (one.same.2 (one.same.1.mpr held)).symm.trans shown⟩
  | again one _ ih =>
    obtain ⟨held, shown⟩ := ih accepted
    exact ⟨one.same.1.mpr held, (one.same (evaluate := evaluate)).2.symm.trans shown⟩

end Step

end Noctium.Verification.ReuseReroute
