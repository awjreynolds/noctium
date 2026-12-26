import Noctium.Verification.ReuseCoordinates
import Noctium.Verification.ReuseRuns
import Noctium.Verification.ShippedRewrites

/-! The default passes over reused rows. An ordinary build drops a range check
that an earlier check on the same name covers and an assertion already made on
the same name. This file proves both passes exact for the evaluator the reuse
theorems use, so those theorems also describe the artifact that ships. -/
namespace Noctium.Verification.ReuseShipped

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseExact ReuseCompiled ReuseCoordinates ReuseRuns
open Noctium.Backend.RangeDedup (key? assertionOperand?)
open ShippedRewrites (defaultRewrites rewrittenRows)

/-- A value that passes a range check passes every wider one. This is all the
default passes need from an evaluator. -/
def RangeRule (evaluate : Evaluator) : Prop :=
  ∀ value narrow wide, 0 < narrow → narrow ≤ wide → wide ≤ ScalarPolicy.maxBits →
    evaluate {op := some (toJson "constrain_bits"), bits := some (toJson narrow)}
        {val := some [value]} = some [] →
      evaluate {op := some (toJson "constrain_bits"), bits := some (toJson wide)}
        {val := some [value]} = some []

section Fields

private theorem guard_some (condition : Prop) [Decidable condition] (witness : Unit) :
    guard (f := Option) condition = some witness ↔ condition := by
  cases witness
  by_cases test : condition <;> simp [guard, test, pure, failure]

private theorem string_field {raw : Json} {name text : String}
    (read : (raw.getObjVal? name >>= Json.getStr?).toOption = some text) :
    field raw name = some (toJson text) := by
  unfold field
  cases found : raw.getObjVal? name with
  | error => simp [found, bind, Except.bind, Except.toOption] at read
  | ok value =>
    cases value <;> simp [found, bind, Except.bind, Except.toOption, Json.getStr?, throw, throwThe,
      MonadExceptOf.throw, pure, Except.pure] at read
    subst read
    rfl

private theorem nat_field {raw : Json} {name : String} {number : Nat}
    (read : (raw.getObjVal? name >>= Json.getNat?).toOption = some number) :
    field raw name = some (toJson number) := by
  unfold field
  cases found : raw.getObjVal? name with
  | error => simp [found, bind, Except.bind, Except.toOption] at read
  | ok value =>
    rw [found] at read
    cases value with
    | num value =>
      obtain ⟨mantissa, exponent⟩ := value
      cases mantissa <;> cases exponent
      case ofNat.zero =>
        cases Option.some.inj read
        rfl
      all_goals exact nomatch (show (none : Option Nat) = some number from read)
    | _ => exact nomatch (show (none : Option Nat) = some number from read)

/-- A row holds no field beyond the ones its size accounts for. -/
private theorem only_fields {raw : Json} (built : Built raw)
    {object : Std.TreeMap.Raw String Json compare} (parsed : raw.getObj?.toOption = some object)
    {labels : List String} (nodup : labels.Nodup) (size : object.size = labels.length)
    (present : ∀ label ∈ labels, (field raw label).isSome) {name : String}
    (other : name ∉ labels) : field raw name = none := by
  obtain ⟨op, fields, rfl⟩ := built
  let whole := Std.TreeMap.Raw.ofList (("op", toJson op) :: fields) compare
  have shape : object = whole := (Option.some.inj parsed).symm
  have wf : whole.WF := Std.TreeMap.Raw.WF.ofList
  have reads : ∀ label, field (instruction op fields) label = whole[label]? := by
    intro label
    change (match whole[label]? with
      | some value => Except.ok value
      | none => throw _ : Except String Json).toOption = _
    cases whole[label]? <;> rfl
  have count : ∀ (labels : List String) (tree : Std.TreeMap.Raw String Json compare), tree.WF →
      labels.Nodup → tree.size = labels.length → (∀ label ∈ labels, label ∈ tree) →
      ∀ name, name ∉ labels → name ∉ tree := by
    intro labels
    induction labels with
    | nil =>
      intro tree wf _ size _ name _
      refine Std.TreeMap.Raw.not_mem_of_isEmpty wf ?_
      rw [Std.TreeMap.Raw.isEmpty_eq_size_eq_zero wf, size]
      rfl
    | cons label rest ih =>
      intro tree wf nodup size inside name other
      have rested := ih (tree.erase label) wf.erase (List.nodup_cons.mp nodup).2
        (by
          have here := Std.TreeMap.Raw.mem_iff_contains.mp (inside label (by simp))
          rw [Std.TreeMap.Raw.size_erase wf, ite_eq_left here, size]
          rfl)
        (fun found member => (Std.TreeMap.Raw.mem_erase wf).mpr
          ⟨fun equal => (List.nodup_cons.mp nodup).1
              (Std.LawfulEqCmp.eq_of_compare equal ▸ member),
            inside found (List.mem_cons_of_mem _ member)⟩)
        name fun member => other (List.mem_cons_of_mem _ member)
      exact fun member => rested ((Std.TreeMap.Raw.mem_erase wf).mpr
        ⟨fun equal => other (by simp [Std.LawfulEqCmp.eq_of_compare equal]), member⟩)
  rw [reads]
  have absent := count labels whole wf nodup (shape ▸ size) (fun label member => by
    rw [Std.TreeMap.Raw.mem_iff_isSome_getElem? wf, ← reads]
    exact present label member) name other
  exact Std.TreeMap.Raw.getElem?_eq_none wf absent

private theorem read_reference (values : Values) {name : String}
    (front : name.startsWith '%' = true) : readTexts values [name] = some [values name] := by
  have other : name.startsWith "0x" = false := by
    simp only [String.startsWith_char_eq_head?, beq_iff_eq] at front
    cases hex : name.startsWith "0x"
    · rfl
    · obtain ⟨suffix, equal⟩ := String.startsWith_string_iff.mp hex
      rw [← equal] at front
      simp at front
  simp [readTexts, readText, other]

/-- What the evaluator sees of a check on one name. -/
private structure Checks (raw : Json) (constants : Parameters) (reads : List Value → Operands)
    (name : String) : Prop where
  parameters : parameters raw = constants
  operands : ∀ values, operands values raw = reads [values name]
  outputs : outputs raw = []
  quiet : observed raw = false

private theorem Checks.holds {raw : Json} {constants : Parameters}
    {reads : List Value → Operands} {name : String} (checks : Checks raw constants reads name)
    {evaluate : Evaluator} {values : Values} :
    Holds evaluate values raw ↔ evaluate constants (reads [values name]) = some [] := by
  have input : isInput raw = false := by
    have quiet := checks.quiet
    unfold observed at quiet
    simp only [Bool.or_eq_false_iff] at quiet
    exact quiet.1.1
  unfold Holds
  rw [input, checks.parameters, checks.operands, checks.outputs]
  simp

private theorem range_checks {raw : Json} (built : Built raw) {name : String} {bits : Nat}
    (key : key? raw = some (name, bits)) :
    Checks raw {op := some (toJson "constrain_bits"), bits := some (toJson bits)}
      (fun values => {val := some values}) name ∧ 0 < bits ∧ bits ≤ ScalarPolicy.maxBits := by
  simp only [key?, bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq,
    Prod.mk.injEq, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at key
  obtain ⟨object, parsed, _, size, _, opcode, _, rfl, _, operand, _, front, _, width, _, bound,
    rfl, rfl⟩ := key
  have op := string_field opcode
  have val := string_field operand
  have size' := nat_field width
  have absent := fun name => only_fields built parsed (labels := ["op", "val", "bits"])
    (by decide) size (by simp [op, val, size']) (name := name)
  refine ⟨⟨?_, fun values => ?_, ?_, ?_⟩, bound⟩
  · simp [parameters, op, size', absent]
  · simp [operands, readField, val, absent, texts_string, read_reference values front]
  · simp [outputs, absent]
  · simp [observed, isInput, ReuseSemantics.opcode, op, toJson]

private theorem assertion_checks {raw : Json} (built : Built raw) {name : String}
    (key : assertionOperand? raw = some name) :
    Checks raw {op := some (toJson "assert")} (fun values => {cond := some values}) name := by
  simp only [assertionOperand?, bind, Option.bind_eq_some_iff, guard_some, pure,
    Option.some.injEq, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at key
  obtain ⟨object, parsed, _, size, _, opcode, _, rfl, _, operand, _, front, rfl⟩ := key
  have op := string_field opcode
  have cond := string_field operand
  have absent := fun name => only_fields built parsed (labels := ["op", "cond"])
    (by decide) size (by simp [op, cond]) (name := name)
  refine ⟨?_, fun values => ?_, ?_, ?_⟩
  · simp [parameters, op, absent]
  · simp [operands, readField, cond, absent, texts_string, read_reference values front.1.1]
  · simp [outputs, absent]
  · simp [observed, isInput, ReuseSemantics.opcode, op, toJson]

end Fields

section Passes

variable {evaluate : Evaluator}

/-- `later` adds nothing once `earlier` holds. It shows nothing and does not
mark a rejected source. -/
private def Covered (evaluate : Evaluator) (earlier later : Json) : Prop :=
  (∀ values, Holds evaluate values earlier → Holds evaluate values later) ∧
    observed later = false ∧ Ordinary later

/-- A pass accepts the same assignments, shows the same values and keeps every
mark of a rejected source. -/
private def Exact (evaluate : Evaluator) (pass : Array Json → Array Json) : Prop :=
  ∀ rows, (∀ raw ∈ rows.toList, Built raw) →
    (∀ values,
        (Accepts evaluate values (pass rows).toList ↔ Accepts evaluate values rows.toList) ∧
          observations values (pass rows).toList = observations values rows.toList) ∧
      ∀ raw ∈ rows.toList, ¬ Ordinary raw → raw ∈ (pass rows).toList

/-- A pass that only drops covered rows is exact. -/
private theorem pass_exact (pass : Array Json → Array Json) (empty : pass #[] = #[])
    (sublist : ∀ rows, (pass rows).toList.Sublist rows.toList)
    (push : ∀ prior raw, pass (prior.push raw) = (pass prior).push raw ∨
      (pass (prior.push raw) = pass prior ∧ ∃ earlier ∈ (pass prior).toList,
        Built earlier → Built raw → Covered evaluate earlier raw)) : Exact evaluate pass := by
  intro rows built
  suffices all : ∀ items : List Json, (∀ raw ∈ items.reverse, Built raw) →
      (∀ values, (Accepts evaluate values (pass items.reverse.toArray).toList ↔
          Accepts evaluate values items.reverse) ∧
        observations values (pass items.reverse.toArray).toList =
          observations values items.reverse) ∧
        ∀ raw ∈ items.reverse, ¬ Ordinary raw → raw ∈ (pass items.reverse.toArray).toList by
    simpa using all rows.toList.reverse (by simpa using built)
  intro items
  induction items with
  | nil => simp [empty]
  | cons raw rest ih =>
    rw [List.reverse_cons]
    intro built
    obtain ⟨same, marks⟩ := ih fun found member => built found (List.mem_append_left _ member)
    have appended : (rest.reverse ++ [raw]).toArray = rest.reverse.toArray.push raw := by simp
    have split : ∀ values (rows : List Json), observations values (rows ++ [raw]) =
        observations values rows ++ observations values [raw] := by
      intro values rows
      simp [observations]
    rw [appended]
    rcases push rest.reverse.toArray raw with kept | ⟨dropped, earlier, member, covers⟩
    · rw [kept, Array.toList_push]
      refine ⟨fun values => ⟨?_, ?_⟩, fun found member odd => ?_⟩
      · rw [Accepts.append, Accepts.append, (same values).1]
      · rw [split, split, (same values).2]
      · rcases List.mem_append.mp member with old | new
        · exact List.mem_append_left _ (marks found old odd)
        · exact List.mem_append_right _ new
    · have before : earlier ∈ rest.reverse := by simpa using (sublist _).subset member
      obtain ⟨holds, quiet, ordinary⟩ := covers (built earlier (List.mem_append_left _ before))
        (built raw (by simp))
      rw [dropped]
      refine ⟨fun values => ⟨?_, ?_⟩, fun found member odd => ?_⟩
      · rw [Accepts.append, (same values).1]
        refine ⟨fun accepted => ⟨accepted, fun found member => ?_⟩, And.left⟩
        rw [List.mem_singleton.mp member]
        exact holds values (accepted earlier before)
      · rw [split, (same values).2]
        simp [observations, quiet]
      · rcases List.mem_append.mp member with old | new
        · exact marks found old odd
        · exact absurd (List.mem_singleton.mp new ▸ ordinary) odd

private theorem Checks.ordinary {raw : Json} {constants : Parameters}
    {reads : List Value → Operands} {name op : String} (checks : Checks raw constants reads name)
    (named : constants.op = some (toJson op)) (other : op ≠ "noctium_invalid_lowering") :
    Ordinary raw := by
  have found : field raw "op" = some (toJson op) :=
    (congrArg Parameters.op checks.parameters).trans named
  unfold Ordinary opcode
  rw [found]
  simpa [toJson] using other

private theorem range_exact (rule : RangeRule evaluate) :
    Exact evaluate Backend.RangeDedup.run :=
  pass_exact _ rfl Backend.RangeDedup.sublist
    fun prior raw => (Backend.RangeDedup.run_push prior raw).imp_right
      fun ⟨dropped, earlier, member, name, narrow, wide, first, second, le⟩ =>
        ⟨dropped, earlier, member, fun builtFirst builtSecond => by
          obtain ⟨one, positive, _⟩ := range_checks builtFirst first
          obtain ⟨two, _, bound⟩ := range_checks builtSecond second
          exact ⟨fun values held => two.holds.mpr
              (rule _ _ _ positive le bound (one.holds.mp held)),
            two.quiet, two.ordinary rfl (by decide)⟩⟩

private theorem assertion_exact :
    Exact evaluate Backend.RangeDedup.removeDuplicateAssertions :=
  pass_exact _ rfl
    Backend.RangeDedup.removeDuplicateAssertions_sublist
    fun prior raw => (Backend.RangeDedup.removeDuplicateAssertions_push prior raw).imp_right
      fun ⟨dropped, earlier, member, name, first, second⟩ =>
        ⟨dropped, earlier, member, fun builtFirst builtSecond => by
          have one := assertion_checks builtFirst first
          have two := assertion_checks builtSecond second
          exact ⟨fun values held => two.holds.mpr (one.holds.mp held), two.quiet,
            two.ordinary rfl (by decide)⟩⟩

theorem rewrittenRows_sublist (rows : Array Json) :
    (rewrittenRows rows).toList.Sublist rows.toList :=
  (Backend.RangeDedup.removeDuplicateAssertions_sublist _).trans (Backend.RangeDedup.sublist _)

/-- Both default passes accept the same assignments as their input and show the
same values, for rows the compiler wrote. No name changes its value. -/
theorem passes_exact (rule : RangeRule evaluate) {rows : Array Json}
    (built : ∀ raw ∈ rows.toList, Built raw) (values : Values) :
    (Accepts evaluate values (rewrittenRows rows).toList ↔ Accepts evaluate values rows.toList) ∧
      observations values (rewrittenRows rows).toList = observations values rows.toList := by
  have one := (range_exact rule rows built).1 values
  have two := (assertion_exact (evaluate := evaluate) _ fun raw member =>
    built raw ((Backend.RangeDedup.sublist rows).subset member)).1 values
  exact ⟨two.1.trans one.1, two.2.trans one.2⟩

/-- The passes keep the mark of a rejected source. -/
private theorem passes_mark {rows : Array Json} (built : ∀ raw ∈ rows.toList, Built raw)
    {raw : Json} (member : raw ∈ rows.toList) (odd : ¬ Ordinary raw) :
    raw ∈ (rewrittenRows rows).toList := by
  have none : RangeRule fun _ _ => Option.none := fun _ _ _ _ _ _ impossible => nomatch impossible
  exact (assertion_exact (evaluate := fun _ _ => Option.none) _ fun raw member =>
      built raw ((Backend.RangeDedup.sublist rows).subset member)).2 raw
    ((range_exact none rows built).2 raw member odd) odd

private theorem same_values {first second : List Json}
    (same : ∀ values, (Accepts evaluate values first ↔ Accepts evaluate values second) ∧
      observations values first = observations values second) :
    SameBehavior evaluate first second :=
  ⟨fun values accepted => ⟨values, (same values).1.mp accepted, fun _ _ => rfl,
      (same values).2.symm⟩,
    fun values accepted => ⟨(same values).1.mpr accepted, (same values).2⟩⟩

/-- The rows an ordinary build ships behave as the rows it lowered. -/
theorem passes_same (rule : RangeRule evaluate) {rows : Array Json}
    (built : ∀ raw ∈ rows.toList, Built raw) :
    SameBehavior evaluate (rewrittenRows rows).toList rows.toList ∧
      SameBehavior evaluate rows.toList (rewrittenRows rows).toList :=
  ⟨same_values (passes_exact rule built), same_values fun values =>
    ⟨(passes_exact rule built values).1.symm, (passes_exact rule built values).2.symm⟩⟩

theorem same_trans {first second third : List Json} (left : SameBehavior evaluate first second)
    (right : SameBehavior evaluate second third) : SameBehavior evaluate first third := by
  constructor
  · intro values accepted
    obtain ⟨middle, held, same, shown⟩ := left.sound values accepted
    obtain ⟨last, done, others, seen⟩ := right.sound middle held
    exact ⟨last, done, fun name plain => (others name plain).trans (same name plain),
      seen.trans shown⟩
  · intro values accepted
    obtain ⟨held, shown⟩ := right.complete values accepted
    obtain ⟨first, seen⟩ := left.complete values held
    exact ⟨first, seen.trans shown⟩

end Passes

section Programs

variable {evaluate : Evaluator}

private theorem bind_ok {ε α β : Type} {first : Except ε α} {next : α → Except ε β}
    {result : β} :
    (first >>= next) = .ok result ↔ ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

/-- A shipped artifact that passed the producer gate came from a lowering that
rejected nothing. The lowering with the passes off need not be accepted. -/
private theorem shipped_clean {expected : Native.Expected} {program : Json} {final : LowerState}
    (accepted : Native.validate expected program = .ok ())
    (rows : Native.arrayField program "instructions" = .ok (rewrittenRows final.instructions))
    (built : ∀ raw ∈ final.instructions.toList, Built raw) : ¬ Rejected final := by
  rintro ⟨message, member⟩
  refine validated_clean (state := {final with instructions := rewrittenRows final.instructions})
    accepted rows ⟨message, passes_mark built member fun ordinary => ordinary ?_⟩
  unfold opcode instruction
  rw [field_mkObj]
  rfl

/-- What an ordinary build of a circuit ships, and the lowering behind it. -/
theorem circuit_shipped {circuit : Circuit} {program : Json}
    (accepted : lowerCircuit circuit defaultRewrites = .ok program) :
    let final := ((lowerBody (Passes.pruneCircuit circuit)).run {}).2
    Native.arrayField program "instructions" = .ok (rewrittenRows final.instructions) ∧
      Traced fabLayout final ∧ ¬ Rejected final := by
  intro final
  have rows := ShippedRewrites.lowerCircuit_shipped_rows accepted
  have traced : Traced fabLayout final :=
    (ReuseProgram.keeps_body (layout := fabLayout) fabLayouts _).run
  refine ⟨rows, traced, ?_⟩
  simp only [lowerCircuit, bind_ok] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, gate⟩
  cases produced : (lowerBody (Passes.pruneCircuit circuit)).run {} with
  | mk value state =>
    simp only [produced, bind_ok] at gate
    rcases gate with ⟨_, _, checked⟩
    obtain ⟨rfl, valid⟩ := (validateProduced_ok _ _ _ _).mp checked
    exact shipped_clean valid rows traced.built

/-- What an ordinary build of a ledger call ships, and the lowering behind it. -/
theorem entrypoint_shipped {state : List StateDecl} {entry : Entrypoint} {program : Json}
    (accepted : lowerEntrypoint state entry defaultRewrites = .ok program) :
    ∃ plan, Impact.lowerLedger state (Passes.pruneEntrypoint entry) = .ok plan ∧
      let final := ((lowerEntrypointBody (Passes.pruneEntrypoint entry) plan).run {}).2
      Native.arrayField program "instructions" = .ok (rewrittenRows final.instructions) ∧
        Traced fabLayout final ∧ ¬ Rejected final := by
  obtain ⟨plan, _, planned, _, valid, rows⟩ :=
    lowerEntrypoint_validation_and_instructions_with_rewrites state entry defaultRewrites program
      accepted
  have traced := (ReuseProgram.keeps_entrypointBody (layout := fabLayout) fabLayouts
    (Passes.pruneEntrypoint entry) plan).run
  exact ⟨plan, planned, rows, traced, shipped_clean valid rows traced.built⟩

/-- `HitExact` for a shipped program. Undoing the reuse is compared with the
shipped rows twice: with the passes off, and with the passes run on the result
as a compiler without this reuse would ship it. -/
def ShippedHit (evaluate : Evaluator) (layout : String → Json) (shipped : Array Json)
    (state final : LowerState) (key : Zkir.ExpressionKey) (out : String) : Prop :=
  ∃ (olds : List Nat) (after : List Json),
    (olds[position key]?).map freshName = some out ∧
    final.instructions.toList = state.instructions.toList ++ after ∧
    Misses layout key olds.length ∧
    ∀ {copies later : List Json} {made news : List Nat},
      Emission layout key copies made news → news.length = olds.length → made.Nodup →
      (∀ new ∈ made, final.next ≤ new) → Each (Rerouted (olds.zip news)) after later →
      let apart := state.instructions.toList ++ copies ++ later
      SameBehavior evaluate shipped.toList apart ∧
        ((∀ raw ∈ copies ++ later, Built raw) →
          SameBehavior evaluate shipped.toList (rewrittenRows apart.toArray).toList)

/-- Join one exact change to the lowered rows with the default passes. -/
theorem shipped_apart (rule : RangeRule evaluate) {final : LowerState} {start : List Json}
    {rest : List Json} (built : ∀ raw ∈ final.instructions.toList, Built raw)
    (kept : ∀ raw ∈ start, raw ∈ final.instructions.toList)
    (same : SameBehavior evaluate final.instructions.toList (start ++ rest)) :
    SameBehavior evaluate (rewrittenRows final.instructions).toList (start ++ rest) ∧
      ((∀ raw ∈ rest, Built raw) → SameBehavior evaluate (rewrittenRows final.instructions).toList
        (rewrittenRows (start ++ rest).toArray).toList) := by
  have joined := same_trans (passes_same rule built).1 same
  refine ⟨joined, fun others => same_trans joined ?_⟩
  have whole := (passes_same rule (rows := (start ++ rest).toArray) fun raw member => ?_).2
  · simpa using whole
  · rcases List.mem_append.mp (by simpa using member) with old | new
    · exact built raw (kept raw old)
    · exact others raw new

theorem shipped_hit (rule : RangeRule evaluate) {layout : String → Json}
    {state final : LowerState} {key : Zkir.ExpressionKey} {out : String}
    (start : Earlier layout state final) (finish : Traced layout final)
    (hit : HitExact layout state final key out) :
    ShippedHit evaluate layout (rewrittenRows final.instructions) state final key out := by
  obtain ⟨olds, after, place, rows, misses, undo⟩ := hit
  refine ⟨olds, after, place, rows, misses, fun miss length nodup unused moved => ?_⟩
  have same := undo miss length nodup unused moved evaluate
  rw [List.append_assoc] at same ⊢
  exact shipped_apart rule finish.built (fun _ => start.grows.member) same

private theorem keeps_shipped (rule : RangeRule evaluate) {layout : String → Json}
    {operation : StateM LowerState Unit} (keeps : Keeps True layout [] operation)
    (clean : ¬ Rejected (operation.run {}).2) :
    let final := (operation.run {}).2
    Lookups layout operation
      (OfRow (ShippedHit evaluate layout (rewrittenRows final.instructions) · final)) :=
  keeps_lookups keeps fun _ found earlier member =>
    match found, member with
    | .row _ _, member => shipped_hit rule earlier keeps.run
        (hit_exact earlier.traced keeps.run earlier.grows clean member)
    | .point .., _ => trivial

/-- Every cache hit taken while lowering a circuit is exact in the artifact an
ordinary build ships. -/
theorem circuit_reuse_shipped (rule : RangeRule evaluate) {circuit : Circuit} {program : Json}
    (accepted : lowerCircuit circuit defaultRewrites = .ok program) :
    ∃ shipped, Native.arrayField program "instructions" = .ok shipped ∧
      let body := lowerBody (Passes.pruneCircuit circuit)
      let final := (body.run {}).2
      SameBehavior evaluate shipped.toList final.instructions.toList ∧
        Lookups fabLayout body (OfRow (ShippedHit evaluate fabLayout shipped · final)) := by
  obtain ⟨rows, traced, clean⟩ := circuit_shipped accepted
  exact ⟨_, rows, (passes_same rule traced.built).1,
    keeps_shipped rule (ReuseProgram.keeps_body fabLayouts _) clean⟩

/-- Every cache hit taken while lowering a ledger call is exact in the artifact
an ordinary build ships. -/
theorem entrypoint_reuse_shipped (rule : RangeRule evaluate) {state : List StateDecl}
    {entry : Entrypoint} {program : Json}
    (accepted : lowerEntrypoint state entry defaultRewrites = .ok program) :
    ∃ plan shipped, Impact.lowerLedger state (Passes.pruneEntrypoint entry) = .ok plan ∧
      Native.arrayField program "instructions" = .ok shipped ∧
      let body := lowerEntrypointBody (Passes.pruneEntrypoint entry) plan
      let final := (body.run {}).2
      SameBehavior evaluate shipped.toList final.instructions.toList ∧
        Lookups fabLayout body (OfRow (ShippedHit evaluate fabLayout shipped · final)) := by
  obtain ⟨plan, planned, rows, traced, clean⟩ := entrypoint_shipped accepted
  exact ⟨plan, _, planned, rows, (passes_same rule traced.built).1,
    keeps_shipped rule (ReuseProgram.keeps_entrypointBody fabLayouts _ plan) clean⟩

/-- `OpenExact` for a shipped program. -/
def ShippedOpen (evaluate : Evaluator) (shipped : Array Json) (state final : LowerState)
    (point x y : String) : Prop :=
  ∃ (oldX oldY : Nat) (after : List Json), x = freshName oldX ∧ y = freshName oldY ∧
    final.instructions.toList = state.instructions.toList ++ after ∧
    ∀ {later : List Json} {newX newY : Nat}, newX ≠ newY → final.next ≤ newX → final.next ≤ newY →
      Each (Rerouted [(oldX, newX), (oldY, newY)]) after later →
      let apart := state.instructions.toList ++ openRow point (freshName newX) (freshName newY) ::
        later
      SameBehavior evaluate shipped.toList apart ∧
        ((∀ raw ∈ later, Built raw) →
          SameBehavior evaluate shipped.toList (rewrittenRows apart.toArray).toList)

theorem shipped_open (rule : RangeRule evaluate) {layout : String → Json}
    {state final : LowerState} {point x y : String} (start : Earlier layout state final)
    (finish : Traced layout final) (member : (point, (x, y)) ∈ state.pointCoordinates) :
    ShippedOpen evaluate (rewrittenRows final.instructions) state final point x y := by
  obtain ⟨oldX, oldY, after, first, second, rows, undo⟩ :=
    open_exact start.traced finish start.grows member
  refine ⟨oldX, oldY, after, first, second, rows, fun different one two moved => ?_⟩
  obtain ⟨off, on⟩ := shipped_apart rule finish.built (fun _ => start.grows.member)
    (undo different one two moved evaluate)
  refine ⟨off, fun built => on fun raw inside => ?_⟩
  rcases List.mem_cons.mp inside with rfl | later
  · exact ⟨_, _, rfl⟩
  · exact built raw later

private theorem keeps_shipped_open (rule : RangeRule evaluate) {layout : String → Json}
    {operation : StateM LowerState Unit} (keeps : Keeps True layout [] operation) :
    let final := (operation.run {}).2
    Lookups layout operation
      (OfPoint (ShippedOpen evaluate (rewrittenRows final.instructions) · final)) :=
  keeps_lookups keeps fun _ found earlier member =>
    match found, member with
    | .point .., member => shipped_open rule earlier keeps.run member
    | .row _ _, _ => trivial

/-- Every reuse of opened coordinates is exact in the circuit an ordinary build
ships. -/
theorem circuit_open_shipped (rule : RangeRule evaluate) {circuit : Circuit} {program : Json}
    (accepted : lowerCircuit circuit defaultRewrites = .ok program) :
    ∃ shipped, Native.arrayField program "instructions" = .ok shipped ∧
      let body := lowerBody (Passes.pruneCircuit circuit)
      Lookups fabLayout body (OfPoint (ShippedOpen evaluate shipped · (body.run {}).2)) :=
  ⟨_, (circuit_shipped accepted).1,
    keeps_shipped_open rule (ReuseProgram.keeps_body fabLayouts _)⟩

/-- Every reuse of opened coordinates is exact in the ledger call an ordinary
build ships. -/
theorem entrypoint_open_shipped (rule : RangeRule evaluate) {state : List StateDecl}
    {entry : Entrypoint} {program : Json}
    (accepted : lowerEntrypoint state entry defaultRewrites = .ok program) :
    ∃ plan shipped, Impact.lowerLedger state (Passes.pruneEntrypoint entry) = .ok plan ∧
      Native.arrayField program "instructions" = .ok shipped ∧
      let body := lowerEntrypointBody (Passes.pruneEntrypoint entry) plan
      Lookups fabLayout body (OfPoint (ShippedOpen evaluate shipped · (body.run {}).2)) := by
  obtain ⟨plan, planned, rows, _⟩ := entrypoint_shipped accepted
  exact ⟨plan, _, planned, rows,
    keeps_shipped_open rule (ReuseProgram.keeps_entrypointBody fabLayouts _ plan)⟩

/-- A cached reconstruction in shipped rows opens to the requested coordinates. -/
theorem reconstruction_shipped (rule : RangeRule evaluate) (equality : EqualityRule evaluate)
    {layout : String → Json} {final : LowerState} (traced : Traced layout final)
    (clean : ¬ Rejected final) {x y point : String}
    (cached : (("from_coordinates_jubjub", [x, y], none), point) ∈ final.expressions)
    {values : Values}
    (accepted : Accepts evaluate values (rewrittenRows final.instructions).toList) :
    ∃ actualX actualY, openRow point actualX actualY ∈ final.instructions.toList ∧
      readText values x = some (values actualX) ∧ readText values y = some (values actualY) :=
  reconstruction_exact equality traced clean cached
    ((passes_exact rule traced.built values).1.mp accepted)

end Programs

end Noctium.Verification.ReuseShipped
