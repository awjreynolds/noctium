import Noctium.Verification.ReuseTrace

/-! Rows read back from one cache key differ only in their output names. Any
evaluator therefore gives them the same outputs, whatever the operation is. -/
namespace Noctium.Verification.ReuseKeys

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseTrace

/-- The value of a field is the last entry with its name. -/
theorem field_mkObj (fields : List (String × Json)) (name : String) :
    field (Json.mkObj fields) name =
      fields.reverse.findSome? fun entry => if entry.1 = name then some entry.2 else none := by
  have step : field (Json.mkObj fields) name =
      (Std.TreeMap.Raw.ofList fields compare)[name]? := by
    unfold field Json.mkObj Json.getObjVal?
    cases inside : (Std.TreeMap.Raw.ofList fields compare)[name]? <;>
      simp [Std.TreeMap.Raw.get?_eq_getElem?, inside, Except.toOption, throw, throwThe,
        MonadExceptOf.throw, pure, Except.pure]
  rw [step, Std.TreeMap.Raw.ofList_eq_insertMany_empty,
    Std.TreeMap.Raw.getElem?_insertMany_list Std.TreeMap.Raw.WF.emptyc]
  simp only [Std.TreeMap.Raw.getElem?_emptyc, Option.or_none]
  rw [List.findSomeRev?_eq_findSome?_reverse]
  congr 1
  funext entry
  by_cases same : entry.1 = name
  · simp [same]
  · have different : compare entry.1 name ≠ .eq := fun equal =>
      same (Std.LawfulEqCmp.eq_of_compare equal)
    simp [same, different]

/-- The names a filled row defines. -/
def Body.names (body : Body) (outs : List String) : List String :=
  if body.plural then outs else [outs.headD ""]

/-- Neither an input, a transcript row nor a return, with only operand fields. -/
structure Body.Plain (body : Body) : Prop where
  op : body.op ∉ ["public_input", "private_input", "impact", "output"]
  fixed : ∀ entry ∈ body.fixed, entry.1 ∉ ["op", "output", "outputs"]

private theorem reversed (body : Body) (outs : List String) :
    (("op", toJson body.op) :: (body.fixed ++ [if body.plural then ("outputs", toJson outs)
      else ("output", toJson (outs.headD ""))])).reverse =
    (if body.plural then ("outputs", toJson outs) else ("output", toJson (outs.headD ""))) ::
      (("op", toJson body.op) :: body.fixed).reverse := by
  simp

private theorem field_other (body : Body) (outs : List String) (name : String)
    (other : name ≠ "output" ∧ name ≠ "outputs") : field (body.row outs) name =
      (("op", toJson body.op) :: body.fixed).reverse.findSome? fun entry =>
        if entry.1 = name then some entry.2 else none := by
  unfold Body.row instruction
  rw [field_mkObj, reversed, List.findSome?_cons]
  cases body.plural <;> simp [other.1.symm, other.2.symm]

private theorem Body.Plain.absent {body : Body} (plain : body.Plain) {name : String}
    (output : name = "output" ∨ name = "outputs") :
    (("op", toJson body.op) :: body.fixed).reverse.findSome? (fun entry =>
      if entry.1 = name then some entry.2 else none) = none := by
  rw [List.findSome?_eq_none_iff]
  intro entry member
  rw [List.mem_reverse] at member
  rcases List.mem_cons.mp member with rfl | inside
  · rcases output with rfl | rfl <;> simp
  · have clear := plain.fixed entry inside
    rcases output with rfl | rfl <;> simp_all

theorem Body.Plain.outputs {body : Body} (plain : body.Plain) (outs : List String) :
    outputs (body.row outs) = body.names outs := by
  have first := plain.absent (.inl rfl)
  unfold ReuseSemantics.outputs Body.row instruction Body.names
  rw [field_mkObj, field_mkObj, reversed, List.findSome?_cons, List.findSome?_cons]
  cases body.plural with
  | true => simp only [ite_true, first]; simp [texts_list]
  | false => simp [texts_string]

theorem Body.field_op {body : Body} (plain : body.Plain) (outs : List String) :
    field (body.row outs) "op" = some (toJson body.op) := by
  rw [field_other _ _ _ (by decide), List.reverse_cons, List.findSome?_append]
  have none : body.fixed.reverse.findSome? (fun entry =>
      if entry.1 = "op" then some entry.2 else none) = Option.none := by
    rw [List.findSome?_eq_none_iff]
    intro entry member
    have clear := plain.fixed entry (List.mem_reverse.mp member)
    simp_all
  rw [none]
  rfl

theorem Body.parameters_row (body : Body) (outs others : List String) :
    parameters (body.row outs) = parameters (body.row others) := by
  simp only [parameters, field_other body _ _ (show ("op" : String) ≠ "output" ∧ _ by decide),
    field_other body _ _ (show ("type" : String) ≠ "output" ∧ _ by decide),
    field_other body _ _ (show ("alignment" : String) ≠ "output" ∧ _ by decide),
    field_other body _ _ (show ("len" : String) ≠ "output" ∧ _ by decide),
    field_other body _ _ (show ("index" : String) ≠ "output" ∧ _ by decide),
    field_other body _ _ (show ("start" : String) ≠ "output" ∧ _ by decide),
    field_other body _ _ (show ("bits" : String) ≠ "output" ∧ _ by decide),
    field_other body _ _ (show ("encoding" : String) ≠ "output" ∧ _ by decide),
    field_other body _ _ (show ("message" : String) ≠ "output" ∧ _ by decide)]

theorem Body.readField_row (body : Body) (values : Values) (outs others : List String)
    (name : String) (other : name ≠ "output" ∧ name ≠ "outputs") :
    readField values (body.row outs) name = readField values (body.row others) name := by
  unfold readField
  rw [field_other _ _ _ other, field_other _ _ _ other]

theorem Body.operands_row (body : Body) (values : Values) (outs others : List String) :
    operands values (body.row outs) = operands values (body.row others) := by
  simp only [operands, Operands.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact body.readField_row values outs others _ (by decide)

theorem Body.Plain.opcode {body : Body} (plain : body.Plain) (outs : List String) :
    opcode (body.row outs) = some body.op := by
  unfold ReuseSemantics.opcode
  rw [Body.field_op plain]
  rfl

theorem Body.Plain.unobserved {body : Body} (plain : body.Plain) (outs : List String) :
    isInput (body.row outs) = false ∧ observed (body.row outs) = false := by
  have clear := plain.op
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at clear
  simp [observed, isInput, plain.opcode outs, clear]

private theorem family_plain {name : String} (row : family name ∈ ["add", "mul", "test_eq", "neg",
    "inv", "not"]) : name ∉ ["public_input", "private_input", "impact", "output"] := by
  intro member
  revert row
  revert member name
  decide

private theorem plain_body {op : String} {fixed : List (String × Json)} {plural : _root_.Bool}
    (known : op ∉ ["public_input", "private_input", "impact", "output"])
    (labels : ∀ label ∈ fixed.map Prod.fst, label ∉ ["op", "output", "outputs"]) :
    Body.Plain ⟨op, fixed, plural⟩ :=
  ⟨known, fun _ member => labels _ (List.mem_map_of_mem member)⟩

private theorem position_zero {name stem : String} {texts : List String} {number : Option Nat}
    (named : family name = stem) (single : stem ∉ ["poseidon_permutation_v1", "encode_foreign",
      "encode_bytes32", "encode_bytes"]) : position (name, texts, number) = 0 := by
  unfold position
  rw [named, ite_eq_right single]

/-- Every keyed row is an ordinary operation, and only grouped rows need a
position to pick an output. -/
theorem keyBody_plain (layout : String → Json) (key : Zkir.ExpressionKey) :
    ∀ body, keyBody layout key = some body →
      body.Plain ∧ (body.plural = false → position key = 0) := by
  obtain ⟨name, texts, number⟩ := key
  unfold keyBody
  dsimp only
  intro body found
  split at found
  all_goals first
    | cases found
    | skip
  all_goals refine ⟨plain_body ?_ ?_, ?_⟩
  all_goals first
    | exact fun impossible => Bool.noConfusion impossible
    | exact fun _ => position_zero (by assumption) (by decide)
    | (simp only [List.map_cons, List.map_nil]
       decide)
    | decide
    | exact family_plain (by simp [*])

end Noctium.Verification.ReuseKeys
