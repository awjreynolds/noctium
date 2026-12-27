import Noctium.Verification.ReuseBounds

/-! Every text the lowerer uses to choose between two values reads zero or one.
It is a literal, a checked input, the result of a test or a gate, or a copy or
choice of such a value, and the rows that make it so are in the output. -/
namespace Noctium.Verification.ReuseBounds

open Lean Noctium.Backend Zkir ReuseSemantics ReuseCache ReuseKeys ReuseTrace ReuseReroute
  ReuseCoordinates ReuseRuns ReusePacking

/-- `text` reads a native zero or one. -/
def IsBit (values : Values) (text : String) : Prop :=
  readText values text = some (.native 0) ∨ readText values text = some (.native 1)

/-- The emitted rows force `text` to read a native zero or one. -/
inductive BitText (rows : List Json) : String → Prop
  | zero : BitText rows "0x00"
  | one : BitText rows "0x01"
  | checked {text : String}
      (row : instruction "constrain_to_boolean" [("val", toJson text)] ∈ rows) : BitText rows text
  | compared {a b out : String} {bits : Nat} (named : Named out)
      (row : instruction "less_than" [("a", toJson a), ("b", toJson b),
        ("bits", toJson bits), ("output", toJson out)] ∈ rows) : BitText rows out
  | tested {a b out : String} (named : Named out)
      (row : instruction "test_eq" [("a", toJson a), ("b", toJson b), ("output", toJson out)]
        ∈ rows) : BitText rows out
  | negated {a out : String} (named : Named out)
      (row : instruction "not" [("a", toJson a), ("output", toJson out)] ∈ rows) :
      BitText rows out
  | copied {source out : String} (known : BitText rows source) (named : Named out)
      (row : instruction "copy" [("val", toJson source), ("output", toJson out)] ∈ rows) :
      BitText rows out
  | chosen {bit yes no out : String} (first : BitText rows yes) (second : BitText rows no)
      (named : Named out)
      (row : instruction "cond_select" [("bit", toJson bit), ("a", toJson yes), ("b", toJson no),
        ("output", toJson out)] ∈ rows) : BitText rows out
  | gated {opcode left right middle out : String} {rest : List String}
      (known : opcode ∈ ["and", "or", "xor"]) (inner : Named middle) (named : Named out)
      (gate : instruction opcode [("inputs", toJson [left, right]), ("output", toJson middle)]
        ∈ rows)
      (encoded : instruction "encode" [("input", toJson middle),
        ("outputs", toJson (out :: rest))] ∈ rows) : BitText rows out

theorem BitText.mono {rows more : List Json} {text : String} (known : BitText rows text)
    (subset : ∀ raw ∈ rows, raw ∈ more) : BitText more text := by
  induction known with
  | zero => exact .zero
  | one => exact .one
  | checked row => exact .checked (subset _ row)
  | compared named row => exact .compared named (subset _ row)
  | tested named row => exact .tested named (subset _ row)
  | negated named row => exact .negated named (subset _ row)
  | copied _ named row ih => exact .copied ih named (subset _ row)
  | chosen _ _ named row left right => exact .chosen left right named (subset _ row)
  | gated known inner named gate encoded =>
    exact .gated known inner named (subset _ gate) (subset _ encoded)

/-- What an evaluator must do for tests, gates and Boolean checks to give a
native zero or one. Each rule only limits rows the evaluator accepts. -/
structure BitRules (evaluate : Evaluator) : Prop where
  check : ∀ values outs, evaluate {op := some (toJson "constrain_to_boolean")}
    {val := values} = some outs → values = some [.native 0] ∨ values = some [.native 1]
  compare : ∀ (bits : Nat) a b outs,
    evaluate {op := some (toJson "less_than"), bits := some (toJson bits)} {a, b} = some outs →
    outs = [.native 0] ∨ outs = [.native 1]
  test : ∀ a b outs, evaluate {op := some (toJson "test_eq")} {a, b} = some outs →
    outs = [.native 0] ∨ outs = [.native 1]
  not : ∀ a outs, evaluate {op := some (toJson "not")} {a} = some outs →
    outs = [.native 0] ∨ outs = [.native 1]
  copy : ∀ value outs, evaluate {op := some (toJson "copy")} {val := some [value]} = some outs →
    outs = [value]
  select : ∀ bit yes no outs, evaluate {op := some (toJson "cond_select")}
    {bit, a := some [yes], b := some [no]} = some outs → outs = [yes] ∨ outs = [no]
  gate : ∀ opcode ∈ ["and", "or", "xor"], ∀ inputs outs,
    evaluate {op := some (toJson opcode)} {inputs} = some outs → ∃ set, outs = [.bool set]
  encode : ∀ set outs, evaluate {op := some (toJson "encode")}
    {input := some [.bool set]} = some outs → outs = [.native set.toNat]

section Reads

variable {evaluate : Evaluator} {values : Values}

theorem read_one (values : Values) : readText values "0x01" = some (.native 1) := by
  have one : fieldImmediate 1 = "0x01" := by decide
  exact one ▸ read_immediate values (by decide)

/-- Read the constants and operands of one spelled out row. -/
local macro "row_reads" : tactic => `(tactic| (
  congr 1 <;> simp [parameters, operands, readField, instruction, field_mkObj, texts_string,
    texts_list]))

local macro "ordinary_row" : tactic => `(tactic|
  simp [isInput, opcode, instruction, field_mkObj, toJson])

/-- An accepted assignment gives every such text zero or one. -/
theorem BitText.reads (rules : BitRules evaluate) {rows : List Json} {text : String}
    (known : BitText rows text) (accepted : Accepts evaluate values rows) :
    IsBit values text := by
  unfold IsBit
  induction known with
  | zero => exact .inl (read_zero values)
  | one => exact .inr (read_one values)
  | @checked text row =>
    have run := row_run accepted row (by ordinary_row)
    exact (rules.check (readTexts values [text]) _ (by rw [← run]; row_reads)).imp reads_one.mp
      reads_one.mp
  | @compared a b out bits named row =>
    have run := row_run accepted row (by ordinary_row)
    have same := rules.compare bits (readTexts values [a]) (readTexts values [b]) _
      (by rw [← run]; row_reads)
    rw [named_read named]
    simpa [outputs, instruction, field_mkObj, texts_string] using same
  | @tested a b out named row =>
    have run := row_run accepted row (by ordinary_row)
    have same := rules.test (readTexts values [a]) (readTexts values [b]) _
      (by rw [← run]; row_reads)
    rw [named_read named]
    simpa [outputs, instruction, field_mkObj, texts_string] using same
  | @negated a out named row =>
    have run := row_run accepted row (by ordinary_row)
    have same := rules.not (readTexts values [a]) _ (by rw [← run]; row_reads)
    rw [named_read named]
    simpa [outputs, instruction, field_mkObj, texts_string] using same
  | @copied source out _ named row ih =>
    have run := row_run accepted row (by ordinary_row)
    rw [named_read named]
    refine ih.imp (fun read => ?_) fun read => ?_
    all_goals
      have same := rules.copy _ _ (by rw [← run, ← reads_one.mpr read]; row_reads)
      simpa [outputs, instruction, field_mkObj, texts_string] using same
  | @chosen bit yes no out _ _ named row one two =>
    have run := row_run accepted row (by ordinary_row)
    rw [named_read named]
    have either : ∀ {x y : Value}, readText values yes = some x → readText values no = some y →
        some (values out) = some x ∨ some (values out) = some y := fun {x y} first second => by
      have same := rules.select (readTexts values [bit]) x y _ (by
        rw [← run, ← reads_one.mpr first, ← reads_one.mpr second]; row_reads)
      simpa [outputs, instruction, field_mkObj, texts_string] using same
    rcases one with one | one <;> rcases two with two | two <;>
      rcases either one two with same | same <;> simp [same]
  | @gated opcode left right middle out rest known inner named gate encoded =>
    have first := row_run accepted gate (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at known
      rcases known with rfl | rfl | rfl <;> ordinary_row)
    have second := row_run accepted encoded (by ordinary_row)
    obtain ⟨set, same⟩ := rules.gate opcode known (readTexts values [left, right]) _ (by
      rw [← first]; row_reads)
    have held : values middle = .bool set := by
      simpa [outputs, instruction, field_mkObj, texts_string] using same
    have last := rules.encode set _ (by
      rw [← second, ← held, ← reads_one.mpr (named_read inner)]; row_reads)
    have listed : outputs (instruction "encode" [("input", toJson middle),
        ("outputs", toJson (out :: rest))]) = out :: rest := by
      simp [outputs, instruction, field_mkObj, texts_list]
    rw [listed] at last
    simp only [List.map_cons, List.cons.injEq] at last
    rw [named_read named, last.1]
    cases set <;> simp

end Reads

end Noctium.Verification.ReuseBounds
