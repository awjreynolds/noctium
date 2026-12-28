import Noctium.Verification.ReuseFrame
import Noctium.Verification.ReuseWhole

/-! Every byte leaf is below 256. A leaf is a literal, a checked input, a
decoded byte, or a copy or choice of such a value, and the rows that make it so
are in the output before any row that uses the leaf. -/
namespace Noctium.Verification.ReuseBounds

open Lean Noctium.Backend Zkir ReuseSemantics ReuseCache ReuseKeys ReuseTrace ReuseReroute
  ReuseCoordinates ReuseHelpers ReuseFrame ReuseRuns ReusePacking ReuseLeaves

open Noctium.Backend.Zkir.Internal (rejectLowering lowerBytes selectOperands encodeByte lowerByteAtFromBytes
  lowerFixedByteAt lowerRawFixedByteAt lowerReversedBytes32ByteAt lowerFixedSlice
  lowerFixedConcat lowerFixedReverse encodeFixedBytes byteChunks lowerFixedBytesFromChunks)

/-- The emitted rows force `text` to read a native value below 256. -/
inductive ByteText (rows : List Json) : String → Prop
  | literal {value : Nat} (small : value < 256) : ByteText rows (fieldImmediate value)
  | checked {text : String} {bits : Nat} (narrow : bits ≤ 8)
      (row : instruction "constrain_bits" [("val", toJson text), ("bits", toJson bits)] ∈ rows) :
      ByteText rows text
  | zero {text : String} (row : instruction "constrain_eq"
      [("a", toJson text), ("b", toJson ("0x00" : String))] ∈ rows) : ByteText rows text
  | copied {source out : String} (known : ByteText rows source) (named : Named out)
      (row : instruction "copy" [("val", toJson source), ("output", toJson out)] ∈ rows) :
      ByteText rows out
  | chosen {bit yes no out : String} (first : ByteText rows yes) (second : ByteText rows no)
      (named : Named out)
      (row : instruction "cond_select" [("bit", toJson bit), ("a", toJson yes), ("b", toJson no),
        ("output", toJson out)] ∈ rows) : ByteText rows out
  | decoded {bytes middle out : String} {rest : List String} {index : Nat}
      (inner : Named middle) (named : Named out)
      (read : instruction "nth" [("bytes", toJson (bytes : String)), ("index", toJson index),
        ("output", toJson middle)] ∈ rows)
      (encoded : instruction "encode" [("input", toJson middle),
        ("outputs", toJson (out :: rest))] ∈ rows) : ByteText rows out

theorem ByteText.mono {rows more : List Json} {text : String} (known : ByteText rows text)
    (subset : ∀ raw ∈ rows, raw ∈ more) : ByteText more text := by
  induction known with
  | literal small => exact .literal small
  | checked narrow row => exact .checked narrow (subset _ row)
  | zero row => exact .zero (subset _ row)
  | copied _ named row ih => exact .copied ih named (subset _ row)
  | chosen _ _ named row one two => exact .chosen one two named (subset _ row)
  | decoded inner named read encoded =>
    exact .decoded inner named (subset _ read) (subset _ encoded)

/-- What an evaluator must do for the checks above to mean what they say. Each
rule only limits rows the evaluator accepts. -/
structure CheckRules (evaluate : Evaluator) : Prop where
  bits : ∀ values (bits : Nat) outs, bits ≤ 248 →
    evaluate {op := some (toJson "constrain_bits"), bits := some (toJson bits)}
      {val := values} = some outs → ∃ x, x < 2 ^ bits ∧ values = some [.native x]
  equality : EqualityRule evaluate
  copy : ∀ value outs, evaluate {op := some (toJson "copy")} {val := some [value]} = some outs →
    outs = [value]
  select : ∀ bit yes no outs, evaluate {op := some (toJson "cond_select")}
    {bit, a := some [yes], b := some [no]} = some outs → outs = [yes] ∨ outs = [no]
  nth : ∀ bytes (index : Nat) outs,
    evaluate {op := some (toJson "nth"), index := some (toJson index)} {bytes} = some outs →
      ∃ x, x < 256 ∧ outs = [.uint 255 x]
  encode : ∀ x outs, x < 256 → evaluate {op := some (toJson "encode")}
    {input := some [.uint 255 x]} = some outs → outs = [.native x]

section Reads

variable {evaluate : Evaluator} {values : Values}

theorem row_run {op : String} {fields : List (String × Json)} {rows : List Json}
    (accepted : Accepts evaluate values rows) (row : instruction op fields ∈ rows)
    (inside : isInput (instruction op fields) = false) :
    evaluate (parameters (instruction op fields)) (operands values (instruction op fields)) =
      some ((outputs (instruction op fields)).map values) :=
  (accepted _ row).resolve_left (by simp [inside])

theorem named_read {text : String} (named : Named text) :
    readText values text = some (values text) := by
  obtain ⟨index, rfl⟩ := named
  exact readText_fresh values index

/-- An accepted assignment gives every such text a value below 256. -/
theorem ByteText.reads (rules : CheckRules evaluate) {rows : List Json} {text : String}
    (known : ByteText rows text) (accepted : Accepts evaluate values rows) :
    ∃ x, x < 256 ∧ readText values text = some (.native x) := by
  induction known with
  | @literal value small =>
    exact ⟨value, small, read_immediate values (Nat.lt_trans small (by decide))⟩
  | @checked text bits narrow row =>
    have run := row_run accepted row (by
      simp [isInput, opcode, instruction, field_mkObj, toJson])
    obtain ⟨x, below, same⟩ := rules.bits (readTexts values [text]) bits _ (by omega) (by
      rw [← run]
      congr 1 <;> simp [parameters, operands, readField, instruction, field_mkObj, texts_string])
    refine ⟨x, Nat.lt_of_lt_of_le below (Nat.pow_le_pow_right (by decide) narrow), ?_⟩
    exact reads_one.mp same
  | @zero text row =>
    have run := row_run accepted row (by
      simp [isInput, opcode, instruction, field_mkObj, toJson])
    obtain ⟨value, first, second⟩ := rules.equality (readTexts values [text])
      (readTexts values ["0x00"]) _ (by
        rw [← run]
        congr 1 <;> simp [parameters, operands, readField, instruction, field_mkObj, texts_string])
    have zero := reads_one.mp second
    rw [read_zero] at zero
    cases zero
    exact ⟨0, by decide, reads_one.mp first⟩
  | @copied source out _ named row ih =>
    obtain ⟨x, small, read⟩ := ih
    have run := row_run accepted row (by
      simp [isInput, opcode, instruction, field_mkObj, toJson])
    have same := rules.copy (.native x) _ (by
      rw [← run, ← reads_one.mpr read]
      congr 1 <;> simp [parameters, operands, readField, instruction, field_mkObj, texts_string])
    refine ⟨x, small, ?_⟩
    rw [named_read named]
    simpa [outputs, instruction, field_mkObj, texts_string] using same
  | @chosen bit yes no out _ _ named row one two =>
    obtain ⟨x, small, first⟩ := one
    obtain ⟨y, little, second⟩ := two
    have run := row_run accepted row (by
      simp [isInput, opcode, instruction, field_mkObj, toJson])
    have same := rules.select (readTexts values [bit]) (.native x) (.native y) _ (by
      rw [← run, ← reads_one.mpr first, ← reads_one.mpr second]
      congr 1 <;> simp [parameters, operands, readField, instruction, field_mkObj, texts_string])
    rw [named_read named]
    rcases same with same | same
    · exact ⟨x, small, by simpa [outputs, instruction, field_mkObj, texts_string] using same⟩
    · exact ⟨y, little, by simpa [outputs, instruction, field_mkObj, texts_string] using same⟩
  | @decoded bytes middle out rest index inner named read encoded =>
    have first := row_run accepted read (by
      simp [isInput, opcode, instruction, field_mkObj, toJson])
    have second := row_run accepted encoded (by
      simp [isInput, opcode, instruction, field_mkObj, toJson])
    obtain ⟨x, small, same⟩ := rules.nth (readTexts values [bytes]) index _ (by
      rw [← first]
      congr 1 <;> simp [parameters, operands, readField, instruction, field_mkObj, texts_string])
    have held : values middle = .uint 255 x := by
      simpa [outputs, instruction, field_mkObj, texts_string] using same
    have last := rules.encode x _ small (by
      rw [← second, ← held, ← reads_one.mpr (named_read inner)]
      congr 1 <;> simp [parameters, operands, readField, instruction, field_mkObj, texts_string])
    refine ⟨x, small, ?_⟩
    rw [named_read named]
    have listed : outputs (instruction "encode" [("input", toJson middle),
        ("outputs", toJson (out :: rest))]) = out :: rest := by
      simp [outputs, instruction, field_mkObj, texts_list]
    rw [listed] at last
    simp only [List.map_cons, List.cons.injEq] at last
    rw [last.1]

/-- A list of such texts reads one byte each. -/
theorem reads_leaves (rules : CheckRules evaluate) {rows : List Json}
    (accepted : Accepts evaluate values rows) : ∀ {texts : List String},
    (∀ text ∈ texts, ByteText rows text) → ∃ xs : List Nat, xs.length = texts.length ∧
      (∀ x ∈ xs, x < 256) ∧ readTexts values texts = some (xs.map .native)
  | [], _ => ⟨[], rfl, by simp, rfl⟩
  | text :: rest, known => by
    obtain ⟨x, small, first⟩ := (known text (by simp)).reads rules accepted
    obtain ⟨xs, length, others, held⟩ := reads_leaves rules accepted fun other member =>
      known other (List.mem_cons_of_mem _ member)
    refine ⟨x :: xs, congrArg (· + 1) length, ?_, reads_cons.mpr ⟨_, _, rfl, first, held⟩⟩
    exact fun other member => (List.mem_cons.mp member).elim (· ▸ small) (others other)

end Reads

end Noctium.Verification.ReuseBounds
