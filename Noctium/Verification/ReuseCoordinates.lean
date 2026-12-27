import Noctium.Verification.ReuseCompiled

/-! Jubjub coordinate reuse. Two uses are shared. A point rebuilt from `x` and
`y` is cached with the row that opens it and the two equality checks, and the
opened coordinates of any point are cached by the point.

Which semantics: the evaluator is arbitrary. On ZKIR 4.0.0-rc.2, an off-circuit
`check` tests the curve equation with both coordinates, then the subgroup. The
prover stops at the same check. Sharing is sound for any rule that is a function
of the two operands. `reconstruction_exact` then shows that the retained checks
force the opened coordinates to equal `x` and `y` whichever rule is used. -/
namespace Noctium.Verification.ReuseCoordinates

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseCode ReuseKeys
  ReuseTrace
  ReuseReroute ReuseProgram ReuseExact ReuseCompiled

/-- The row that opens one point into its affine coordinates. -/
def openRow (point x y : String) : Json :=
  instruction "into_coordinates" [("point", toJson point), ("outputs", toJson [x, y])]

private theorem open_plain (point : String) :
    Body.Plain ⟨"into_coordinates", [("point", toJson point)], true⟩ := by
  constructor
  · show "into_coordinates" ∉ _
    decide
  · intro entry member
    rw [List.mem_singleton.mp member]
    show ("point" : String) ∉ _
    decide

/-- What opening `point` at `state` returned, compared with opening it again
under new names there. -/
def OpenExact (state final : LowerState) (point x y : String) : Prop :=
  ∃ (oldX oldY : Nat) (after : List Json), x = freshName oldX ∧ y = freshName oldY ∧
    final.instructions.toList = state.instructions.toList ++ after ∧
    ∀ {later : List Json} {newX newY : Nat}, newX ≠ newY → final.next ≤ newX → final.next ≤ newY →
      Each (Rerouted [(oldX, newX), (oldY, newY)]) after later →
      ∀ evaluate, SameBehavior evaluate final.instructions.toList
        (state.instructions.toList ++ openRow point (freshName newX) (freshName newY) :: later)

/-- Every reuse of opened coordinates is exact. -/
theorem open_exact {layout : String → Json} {state final : LowerState} {point x y : String}
    (start : Traced layout state) (finish : Traced layout final) (grows : Grows state final)
    (member : (point, (x, y)) ∈ state.pointCoordinates) : OpenExact state final point x y := by
  obtain ⟨⟨oldX, _, rfl⟩, ⟨oldY, _, rfl⟩⟩ := start.coordinateNames point x y member
  obtain ⟨after, rows⟩ := grows.rows
  refine ⟨oldX, oldY, after, rfl, rfl, rows, ?_⟩
  intro later newX newY different leX leY moved evaluate
  rw [rows]
  refine unshares_same (.step ⟨⟨state.instructions.toList, after, _, _, [oldX, oldY],
    [newX, newY], rfl,
    rfl, open_plain point, fun impossible => Bool.noConfusion impossible, rfl, by simp [different],
    start.coordinates _ _ _ member, fun raw inside new made shown => ?_, moved⟩⟩ (.refl _)) evaluate
  refine finish.rows raw (rows ▸ inside) _ shown new ?_ rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at made
  rcases made with rfl | rfl <;> assumption

/-- What is true of an opened point found in the cache. -/
def OfPoint (holds : LowerState → String → String → String → Prop) (here : LowerState) :
    Found → Prop
  | .point name x y => holds here name x y
  | .row .. => True

theorem keeps_open {layout : String → Json} {operation : StateM LowerState Unit}
    (keeps : Keeps True layout [] operation) :
    Lookups layout operation (OfPoint (OpenExact · (operation.run {}).2)) :=
  keeps_lookups keeps fun _ found earlier member =>
    match found, member with
    | .point .., member => open_exact earlier.traced keeps.run earlier.grows member
    | .row _ _, _ => trivial

/-- Every reuse of opened coordinates while lowering an accepted circuit is exact. -/
theorem circuit_open_exact {circuit : Circuit} {program : Json}
    (accepted : lowerCircuit circuit = .ok program) :
    let body := lowerBody (Passes.pruneCircuit circuit)
    Native.arrayField program "instructions" = .ok (body.run {}).2.instructions ∧
      Lookups fabLayout body (OfPoint (OpenExact · (body.run {}).2)) :=
  ⟨(circuit_reuse_exact accepted).1, keeps_open (keeps_body fabLayouts _)⟩

/-- Every reuse of opened coordinates while lowering an accepted ledger call is
exact. -/
theorem entrypoint_open_exact {state : List StateDecl} {entry : Entrypoint} {program : Json}
    (accepted : lowerEntrypoint state entry = .ok program) :
    ∃ plan, Impact.lowerLedger state (Passes.pruneEntrypoint entry) = .ok plan ∧
      let body := lowerEntrypointBody (Passes.pruneEntrypoint entry) plan
      Native.arrayField program "instructions" = .ok (body.run {}).2.instructions ∧
        Lookups fabLayout body (OfPoint (OpenExact · (body.run {}).2)) := by
  obtain ⟨plan, planned, rows, _⟩ := entrypoint_reuse_exact accepted
  exact ⟨plan, planned, rows, keeps_open (keeps_entrypointBody fabLayouts _ plan)⟩

/-- An accepted equality row reads one value from both operands. -/
def EqualityRule (evaluate : Evaluator) : Prop :=
  ∀ left right outs,
    evaluate {op := some (toJson "constrain_eq")} {a := left, b := right} = some outs →
      ∃ value, left = some [value] ∧ right = some [value]

private theorem equality_reads {evaluate : Evaluator} (rule : EqualityRule evaluate)
    {values : Values} {left right : String}
    (holds : Holds evaluate values
      (instruction "constrain_eq" [("a", toJson left), ("b", toJson right)])) :
    readText values left = readText values right ∧ (readText values left).isSome := by
  let raw := instruction "constrain_eq" [("a", toJson left), ("b", toJson right)]
  have fields : ∀ name, field raw name =
      if name = "b" then some (toJson right) else if name = "a" then some (toJson left)
      else if name = "op" then some (toJson "constrain_eq") else none := by
    intro name
    unfold raw instruction
    rw [field_mkObj]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.findSome?_cons, List.findSome?_nil, eq_comm (a := name)]
    by_cases b : "b" = name
    · simp [b]
    by_cases a : "a" = name
    · simp [a, b]
    by_cases op : "op" = name <;> simp [a, b, op]
  have reads : ∀ name, readField values raw name =
      if name = "b" then readTexts values [right] else if name = "a" then readTexts values [left]
      else if name = "op" then readTexts values ["constrain_eq"] else none := by
    intro name
    unfold readField
    rw [fields]
    split
    · simp [texts_string]
    split
    · simp [texts_string]
    split
    · simp [texts_string]
    · rfl
  have input : isInput raw = false := by
    have op : opcode raw = some "constrain_eq" := by
      unfold opcode
      rw [fields]
      rfl
    simp [isInput, op]
  have run := holds.resolve_left (by rw [input]; decide)
  have shape : operands values raw =
      {a := readTexts values [left], b := readTexts values [right]} := by
    simp [operands, reads]
  have constants : parameters raw = {op := some (toJson "constrain_eq")} := by
    simp [parameters, fields]
  rw [shape, constants] at run
  obtain ⟨value, first, second⟩ := rule _ _ _ run
  have single : ∀ text, readTexts values [text] = some [value] → readText values text =
      some value := by
    intro text held
    unfold readTexts at held
    cases found : readText values text <;> simp_all
  rw [single _ first, single _ second]
  exact ⟨rfl, rfl⟩

/-- A cached reconstruction opens to exactly the requested coordinates. -/
theorem reconstruction_exact {layout : String → Json} {evaluate : Evaluator}
    (rule : EqualityRule evaluate) {state : LowerState} (traced : Traced layout state)
    (clean : ¬ Rejected state) {x y point : String}
    (cached : (("from_coordinates_jubjub", [x, y], none), point) ∈ state.expressions)
    {values : Values} (accepted : Accepts evaluate values state.instructions.toList) :
    ∃ actualX actualY, openRow point actualX actualY ∈ state.instructions.toList ∧
      readText values x = some (values actualX) ∧ readText values y = some (values actualY) := by
  have justified := (traced.cache.resolve_left clean) _ _ cached
  generalize spelled : (("from_coordinates_jubjub", [x, y], none) : Zkir.ExpressionKey) = key
    at justified
  have plain : family "from_coordinates_jubjub" = "from_coordinates_jubjub" := by decide
  cases justified with
  | row simple =>
    rw [← spelled] at simple
    simp [compound, plain] at simple
  | nativeToBool => exact absurd (congrArg Prod.fst spelled) (by simp)
  | boolGate =>
    rename_i opcode _ _ _ _ _ _ _
    have parts := tagged opcode "typed_bool" (by decide)
    have tag : "typed_bool" ++ ":" = "typed_bool:" := by decide
    rw [tag] at parts
    have clash := congrArg (family ·.1) spelled
    simp only [plain, parts.1] at clash
    exact absurd clash (by decide)
  | jubjubPoint xNamed yNamed rebuilt opened xCheck yCheck =>
    cases spelled
    obtain ⟨oldX, rfl⟩ := xNamed
    obtain ⟨oldY, rfl⟩ := yNamed
    refine ⟨_, _, opened, ?_, ?_⟩
    · rw [(equality_reads rule (accepted _ xCheck)).1, readText_fresh]
    · rw [(equality_reads rule (accepted _ yCheck)).1, readText_fresh]

end Noctium.Verification.ReuseCoordinates
