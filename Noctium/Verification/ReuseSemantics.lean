import Noctium.Verification.ReuseAccess
import Noctium.Verification.ScalarLowering

/-! A relation over the raw rows the compiler emits, for any typed evaluator.
A row reads operand names only through their values, so two rows with equal
parameters and equal operand values must define equal outputs. No property of a
hash, curve or byte operation is assumed here. -/
namespace Noctium.Verification.ReuseSemantics

open Lean Noctium.Backend NativeRelation NativeRelationJson ScalarLowering

/-- Every native name, whatever its type, holds one source-level value. -/
abbrev Values := String → Value

/-- Constants of a row. They never depend on the assignment. -/
structure Parameters where
  op : Option Json := none
  type : Option Json := none
  alignment : Option Json := none
  len : Option Json := none
  index : Option Json := none
  start : Option Json := none
  bits : Option Json := none
  encoding : Option Json := none
  message : Option Json := none

/-- Resolved values of each operand field a row can carry. -/
structure Operands where
  a : Option (List Value) := none
  b : Option (List Value) := none
  bit : Option (List Value) := none
  val : Option (List Value) := none
  vals : Option (List Value) := none
  input : Option (List Value) := none
  inputs : Option (List Value) := none
  bytes : Option (List Value) := none
  point : Option (List Value) := none
  scalar : Option (List Value) := none
  native : Option (List Value) := none
  cond : Option (List Value) := none
  guard : Option (List Value) := none

/-- A row either has no accepting outputs or determines all of them. Rows that
only constrain return an empty list. -/
abbrev Evaluator := Parameters → Operands → Option (List Value)

def field (raw : Json) (name : String) : Option Json := (raw.getObjVal? name).toOption

/-- An immediate is a field constant. Any other text names a value. -/
def readText (values : Values) (text : String) : Option Value :=
  if text.startsWith "0x" then
    (decodeImmediate text).toOption.map fun number => .native (scalar number).val
  else some (values text)

def readTexts (values : Values) (texts : List String) : Option (List Value) :=
  texts.mapM (readText values)

/-- Operand texts of one field. Input guards may be null and then read nothing. -/
def texts : Json → Option (List String)
  | .str text => some [text]
  | .arr items => items.toList.mapM fun
    | .str text => some text
    | _ => none
  | _ => none

def readField (values : Values) (raw : Json) (name : String) : Option (List Value) :=
  ((field raw name).bind texts).bind (readTexts values)

def parameters (raw : Json) : Parameters where
  op := field raw "op"
  type := field raw "type"
  alignment := field raw "alignment"
  len := field raw "len"
  index := field raw "index"
  start := field raw "start"
  bits := field raw "bits"
  encoding := field raw "encoding"
  message := field raw "message"

def operands (values : Values) (raw : Json) : Operands where
  a := readField values raw "a"
  b := readField values raw "b"
  bit := readField values raw "bit"
  val := readField values raw "val"
  vals := readField values raw "vals"
  input := readField values raw "input"
  inputs := readField values raw "inputs"
  bytes := readField values raw "bytes"
  point := readField values raw "point"
  scalar := readField values raw "scalar"
  native := readField values raw "native"
  cond := readField values raw "cond"
  guard := readField values raw "guard"

def outputs (raw : Json) : List String :=
  match field raw "output" with
  | some output => (texts output).getD []
  | none => ((field raw "outputs").bind texts).getD []

def opcode (raw : Json) : Option String :=
  match field raw "op" with
  | some (.str name) => some name
  | _ => none

/-- Input rows take their value from a stream, so no evaluator determines it. -/
def isInput (raw : Json) : _root_.Bool :=
  opcode raw == some "public_input" || opcode raw == some "private_input"

def Holds (evaluate : Evaluator) (values : Values) (raw : Json) : Prop :=
  isInput raw = true ∨
    evaluate (parameters raw) (operands values raw) = some ((outputs raw).map values)

def Accepts (evaluate : Evaluator) (values : Values) (rows : List Json) : Prop :=
  ∀ raw ∈ rows, Holds evaluate values raw

/-- What a row shows outside the assignment: input stream values, Impact
transcript groups with their guard, and returned values, in program order. -/
structure Observation where
  row : Parameters
  shown : Operands
  received : List Value

def observed (raw : Json) : _root_.Bool :=
  isInput raw || opcode raw == some "impact" || opcode raw == some "output"

def observations (values : Values) (rows : List Json) : List Observation :=
  (rows.filter observed).map fun raw =>
    ⟨parameters raw, operands values raw, (outputs raw).map values⟩

/-- Every operand text and output name of a row. -/
def mentions (raw : Json) : List String :=
  outputs raw ++ ["a", "b", "bit", "val", "vals", "input", "inputs", "bytes", "point",
    "scalar", "native", "cond", "guard"].flatMap fun name =>
      ((field raw name).bind texts).getD []

private theorem mem_of_lookup {fields : List (String × Json)} {name : String} {value : Json}
    (found : field (Json.mkObj fields) name = some value) : (name, value) ∈ fields := by
  have lookup : (Std.TreeMap.Raw.ofList fields compare)[name]? = some value := by
    unfold field Json.mkObj Json.getObjVal? at found
    cases inside : (Std.TreeMap.Raw.ofList fields compare)[name]? with
    | none => simp [Std.TreeMap.Raw.get?_eq_getElem?, inside, Except.toOption, throw, throwThe,
        MonadExceptOf.throw] at found
    | some other => simpa [Std.TreeMap.Raw.get?_eq_getElem?, inside, Except.toOption, pure,
        Except.pure] using found
  rw [Std.TreeMap.Raw.ofList_eq_insertMany_empty,
    Std.TreeMap.Raw.getElem?_insertMany_list Std.TreeMap.Raw.WF.emptyc] at lookup
  simp only [Std.TreeMap.Raw.getElem?_emptyc, Option.or_none] at lookup
  rw [List.findSomeRev?_eq_findSome?_reverse] at lookup
  obtain ⟨⟨key, held⟩, member, kept⟩ := List.exists_of_findSome?_eq_some lookup
  rw [List.mem_reverse] at member
  split at kept <;> simp at kept
  subst kept
  have same : key = name := Std.LawfulEqCmp.eq_of_compare (by assumption)
  exact same ▸ member

/-- Texts of the fields that can carry a name. -/
def fieldTexts (fields : List (String × Json)) : List String :=
  fields.flatMap fun entry =>
    if ["output", "outputs", "a", "b", "bit", "val", "vals", "input", "inputs", "bytes",
        "point", "scalar", "native", "cond", "guard"].contains entry.1
    then (texts entry.2).getD [] else []

theorem mentions_instruction {op : String} {fields : List (String × Json)} {name : String}
    (shown : name ∈ mentions (Zkir.instruction op fields)) : name ∈ fieldTexts fields := by
  have reach : ∀ label ∈ ["output", "outputs", "a", "b", "bit", "val", "vals", "input",
      "inputs", "bytes", "point", "scalar", "native", "cond", "guard"],
      name ∈ ((field (Zkir.instruction op fields) label).bind texts).getD [] →
        name ∈ fieldTexts fields := by
    intro label known inside
    cases found : field (Zkir.instruction op fields) label with
    | none => simp [found] at inside
    | some value =>
      have member := mem_of_lookup found
      have notOp : label ≠ "op" := by
        rintro rfl
        revert known
        decide
      rcases List.mem_cons.mp member with same | rest
      · exact absurd (congrArg Prod.fst same) notOp
      · refine List.mem_flatMap.mpr ⟨(label, value), rest, ?_⟩
        rw [ite_eq_left (List.contains_iff_mem.mpr known)]
        simpa [found] using inside
  unfold mentions at shown
  rcases List.mem_append.mp shown with output | operand
  · unfold outputs at output
    cases found : field (Zkir.instruction op fields) "output" with
    | some value => exact reach "output" (by decide) (by simpa [found] using output)
    | none => exact reach "outputs" (by decide) (by simpa [found] using output)
  · obtain ⟨label, known, inside⟩ := List.mem_flatMap.mp operand
    exact reach label (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ known)) inside

theorem texts_string (text : String) : texts (toJson text) = some [text] := rfl

theorem texts_list (names : List String) : texts (toJson names) = some names := by
  simp only [toJson, List.toJson, Array.toJson, texts]
  simp only [List.map_toArray, List.mapM_map]
  induction names with
  | nil => rfl
  | cons name rest ih => simp_all [List.mapM_cons]

theorem readText_congr {before after : Values} {text : String}
    (same : after text = before text) : readText after text = readText before text := by
  unfold readText
  rw [same]

theorem readTexts_congr {before after : Values} {names : List String}
    (same : ∀ name ∈ names, after name = before name) :
    readTexts after names = readTexts before names := by
  unfold readTexts
  induction names with
  | nil => rfl
  | cons name rest ih =>
    simp only [List.mapM_cons, readText_congr (same name (by simp)),
      ih fun other member => same other (List.mem_cons_of_mem _ member)]

private theorem readField_congr {before after : Values} {raw : Json} {name : String}
    (same : ∀ text ∈ ((field raw name).bind texts).getD [], after text = before text) :
    readField after raw name = readField before raw name := by
  unfold readField
  cases found : (field raw name).bind texts with
  | none => rfl
  | some names => exact readTexts_congr (by simpa [found] using same)

theorem operands_congr {before after : Values} {raw : Json}
    (same : ∀ name ∈ mentions raw, after name = before name) :
    operands after raw = operands before raw := by
  have reads : ∀ name ∈ ["a", "b", "bit", "val", "vals", "input", "inputs", "bytes", "point",
      "scalar", "native", "cond", "guard"],
      readField after raw name = readField before raw name := fun name member =>
    readField_congr fun text found => same text
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨name, member, found⟩))
  simp only [operands, Operands.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact reads _ (by simp)

theorem outputs_congr {before after : Values} {raw : Json}
    (same : ∀ name ∈ mentions raw, after name = before name) :
    (outputs raw).map after = (outputs raw).map before :=
  List.map_congr_left fun name member => same name (List.mem_append_left _ member)

/-- A row keeps its truth when no name it mentions changes. -/
theorem Holds.frame {evaluate : Evaluator} {before after : Values} {raw : Json}
    (same : ∀ name ∈ mentions raw, after name = before name)
    (holds : Holds evaluate before raw) : Holds evaluate after raw := by
  rcases holds with input | computed
  · exact .inl input
  · right
    rw [operands_congr same, outputs_congr same, computed]

theorem Accepts.frame {evaluate : Evaluator} {before after : Values} {rows : List Json}
    (same : ∀ raw ∈ rows, ∀ name ∈ mentions raw, after name = before name)
    (accepted : Accepts evaluate before rows) : Accepts evaluate after rows :=
  fun raw member => (accepted raw member).frame (same raw member)

theorem Accepts.append {evaluate : Evaluator} {values : Values} {first second : List Json} :
    Accepts evaluate values (first ++ second) ↔
      Accepts evaluate values first ∧ Accepts evaluate values second := by
  simp only [Accepts, List.mem_append]
  constructor
  · exact fun all => ⟨fun raw member => all raw (.inl member),
      fun raw member => all raw (.inr member)⟩
  · rintro ⟨left, right⟩ raw (member | member)
    · exact left raw member
    · exact right raw member

/-- Give one name a value and leave every other name alone. -/
def assign (values : Values) (name : String) (value : Value) : Values :=
  fun found => if found = name then value else values found

theorem assign_same (values : Values) (name : String) (value : Value) :
    assign values name value name = value := by simp [assign]

theorem assign_other (values : Values) {name found : String} (value : Value)
    (different : found ≠ name) : assign values name value found = values found := by
  simp [assign, different]

end Noctium.Verification.ReuseSemantics
