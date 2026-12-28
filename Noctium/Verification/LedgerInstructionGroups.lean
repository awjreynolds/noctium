import Noctium.Verification.LedgerInstructionLayouts

namespace Noctium.Verification.LedgerInstructionGroups

open LedgerInstruction LedgerInstructionCells LedgerInstructionLayouts EvaluatedBounds
open Backend.Impact (Scalar Aligned Op operandGroup)

variable {ctx : EvalContext} {env : EvalEnv}

theorem evaluates_literals (modulus : ctx.modulus = Field.modulus) {codes words : List Nat}
    (evaluated : Evaluates ctx env (codes.map .native) words) : words = codes := by
  induction codes generalizing words with
  | nil => exact evaluates_nil.mp evaluated
  | cons code codes ih =>
    obtain ⟨first, rest, one, more, rfl⟩ := evaluates_cons.mp evaluated
    rw [(native_eval modulus one).1, ih more]

theorem after_literals (modulus : ctx.modulus = Field.modulus) (codes : List Nat)
    {inner : Read α} {outer : Read β} {fields : List Scalar} (build : α → β)
    (step : ∀ words value, Reads inner words value → Reads outer (codes ++ words) (build value))
    (good : ReadsAs ctx env inner fields) : ReadsAs ctx env outer (codes.map .native ++ fields) := by
  intro words evaluated
  obtain ⟨first, rest, one, more, rfl⟩ := evaluates_append.mp evaluated
  rw [evaluates_literals modulus one]
  obtain ⟨value, reads⟩ := good rest more
  exact ⟨build value, step rest value reads⟩

theorem literals_read (modulus : ctx.modulus = Field.modulus) (codes : List Nat) {read : Read α}
    (known : ∃ value, Reads read codes value) : ReadsAs ctx env read (codes.map .native) := by
  intro words evaluated
  rw [evaluates_literals modulus evaluated]
  exact known

private theorem cell_starts {words : List Nat} {value : Cell Nat} (reads : Reads cell words value) :
    ∃ count rest, words = count :: rest ∧ count < 2 ^ 32 := by
  cases words with
  | nil =>
    have none := reads []
    simp [cell, word] at none
  | cons count rest =>
    refine ⟨count, rest, rfl, ?_⟩
    have found := reads []
    by_cases small : count < 2 ^ 32
    · exact small
    · simp [cell, word, small] at found

theorem key_of_cell {words : List Nat} {value : Cell Nat} (reads : Reads cell words value) :
    Reads key words (.value value) := by
  obtain ⟨count, rest, rfl, small⟩ := cell_starts reads
  intro tail
  have found := reads tail
  have large : 2 ^ 32 < Field.modulus - 1 := by decide
  have different : count ≠ Field.modulus - 1 := by omega
  simp only [List.cons_append] at found ⊢
  simp [key, different, found]

theorem popeq_reads (modulus : ctx.modulus = Field.modulus) (cached : Bool) {fields : List Scalar}
    (good : ReadsAs ctx env cell fields) :
    ReadsAs ctx env instruction ([.native (if cached then 0x0d else 0x0c)] ++ fields) := by
  refine after_literals modulus [if cached then 0x0d else 0x0c] (.popeq cached) ?_ good
  intro words value reads tail
  cases cached <;> simp [instruction, word, operands, reads tail]

theorem push_reads (modulus : ctx.modulus = Field.modulus) (storage : Bool) {fields : List Scalar}
    (good : ReadsAs ctx env cell fields) :
    ReadsAs ctx env instruction ([.native (if storage then 0x11 else 0x10), .native 1] ++ fields) := by
  refine after_literals modulus [if storage then 0x11 else 0x10, 1] (.push storage ∘ .cell) ?_ good
  intro words value reads tail
  cases storage <;> simp [instruction, word, operands, state, reads tail]

theorem immediate_reads (modulus : ctx.modulus = Field.modulus) {opcode : Nat}
    (build : Nat → Instruction Nat) (known : opcode < 256)
    (step : ∀ input, operands opcode input = (word (2 ^ 32) input).map fun (value, rest) => (build value, rest))
    (amount : Expr (.uint (2 ^ 32 - 1))) :
    ReadsAs ctx env instruction [.native opcode, .cast .native amount] := by
  intro words evaluated
  obtain ⟨_, rest, one, more, rfl⟩ := evaluates_cons.mp evaluated
  obtain ⟨rfl, _⟩ := native_eval modulus one
  obtain ⟨value, two, rfl⟩ := evaluates_one.mp more
  have small : value < 2 ^ 32 := Nat.lt_of_le_of_lt (cast_word modulus two).2 (by decide)
  exact ⟨build value, fun tail => by simp [instruction, word, known, step, small]⟩

private theorem keys_read {keys : List (List Scalar)} (good : ∀ fields ∈ keys, ReadsAs ctx env cell fields) :
    ReadsAs ctx env (many key keys.length) keys.flatten := by
  induction keys with
  | nil =>
    intro words evaluated
    cases evaluates_nil.mp evaluated
    exact ⟨[], many_nil⟩
  | cons fields keys ih =>
    intro words evaluated
    obtain ⟨first, rest, one, more, rfl⟩ := evaluates_append.mp evaluated
    obtain ⟨value, reads⟩ := good fields (List.mem_cons_self ..) first one
    obtain ⟨values, others⟩ := ih (fun fields inside => good fields (List.mem_cons_of_mem _ inside)) rest more
    exact ⟨.value value :: values, many_cons (key_of_cell reads) others⟩

theorem path_reads (modulus : ctx.modulus = Field.modulus) (pushPath : Bool) {keys : List (List Scalar)}
    {low : Nat} (count : keys.length = low + 1) (small : low < 16)
    (good : ∀ fields ∈ keys, ReadsAs ctx env cell fields) :
    ReadsAs ctx env instruction
      (.native (16 * (if pushPath then 7 else 5) + low) :: keys.flatten) := by
  refine after_literals modulus [16 * (if pushPath then 7 else 5) + low] (.idx false pushPath)
    ?_ (keys_read good)
  intro words value reads tail
  have found := reads tail
  rw [count] at found
  cases pushPath
  · have high : (80 + low) / 16 = 5 := by omega
    have rest : (80 + low) % 16 = low := by omega
    simp [instruction, word, operands, high, rest, found, show 80 + low < 256 by omega]
  · have high : (112 + low) / 16 = 7 := by omega
    have rest : (112 + low) % 16 = low := by omega
    simp [instruction, word, operands, high, rest, found, show 112 + low < 256 by omega]

theorem insert_reads (modulus : ctx.modulus = Field.modulus) (cached : Bool) {low : Nat}
    (small : low < 16) :
    ReadsAs ctx env instruction [.native (16 * (if cached then 10 else 9) + low)] := by
  refine literals_read modulus [16 * (if cached then 10 else 9) + low] ⟨.ins cached low, fun tail => ?_⟩
  cases cached
  · have high : (144 + low) / 16 = 9 := by omega
    have rest : (144 + low) % 16 = low := by omega
    simp [instruction, word, operands, high, rest, show 144 + low < 256 by omega]
  · have high : (160 + low) / 16 = 10 := by omega
    have rest : (160 + low) % 16 = low := by omega
    simp [instruction, word, operands, high, rest, show 160 + low < 256 by omega]

def ReadsState (ctx : EvalContext) (env : EvalEnv) (depth : Nat) (fields : List Scalar) : Prop :=
  ∀ words, Evaluates ctx env fields words →
    ∃ value, depth ≤ words.length ∧ ∀ nesting, depth ≤ nesting → Reads (state nesting) words value

theorem state_literal (modulus : ctx.modulus = Field.modulus) {code : Nat}
    (known : ∃ value, ∀ nesting, Reads (state (nesting + 1)) [code] value) :
    ReadsState ctx env 1 [.native code] := by
  intro words evaluated
  cases evaluates_literals modulus (codes := [code]) evaluated
  obtain ⟨value, reads⟩ := known
  refine ⟨value, Nat.le_refl _, fun nesting deep => ?_⟩
  obtain ⟨nesting, rfl⟩ := Nat.exists_eq_add_of_le' deep
  exact reads nesting

theorem state_tree (modulus : ctx.modulus = Field.modulus) {height : Nat}
    (low : 2 ≤ height) (high : height ≤ 32) :
    ReadsState ctx env 1 [.native (4 + height * 16)] := by
  refine state_literal modulus ⟨.blankTree height, fun nesting tail => ?_⟩
  have tag : (4 + height * 16) % 16 = 4 := by omega
  have size : (4 + height * 16) / 16 = height := by omega
  simp [state, word, tag, size, low, high, show 4 + height * 16 < 2 ^ 32 by omega]

theorem state_cell (modulus : ctx.modulus = Field.modulus) {fields : List Scalar}
    (good : ReadsAs ctx env cell fields) : ReadsState ctx env 1 (.native 1 :: fields) := by
  intro words evaluated
  obtain ⟨tag, rest, one, more, rfl⟩ := evaluates_cons.mp evaluated
  obtain ⟨rfl, _⟩ := native_eval modulus one
  obtain ⟨value, reads⟩ := good rest more
  refine ⟨.cell value, by simp, fun nesting deep tail => ?_⟩
  obtain ⟨nesting, rfl⟩ := Nat.exists_eq_add_of_le' deep
  simp [state, word, reads tail]

theorem state_entry (modulus : ctx.modulus = Field.modulus) {fields : List Scalar}
    (good : ReadsAs ctx env cell fields) :
    ReadsState ctx env 1 (.native 18 :: fields ++ [.native 0]) := by
  intro words evaluated
  obtain ⟨_, last, tagged, zero, rfl⟩ := evaluates_append.mp evaluated
  obtain ⟨tag, rest, one, more, rfl⟩ := evaluates_cons.mp tagged
  obtain ⟨rfl, _⟩ := native_eval modulus one
  cases evaluates_literals modulus (codes := [0]) zero
  obtain ⟨value, reads⟩ := good rest more
  refine ⟨.nullEntry value, by simp, fun nesting deep tail => ?_⟩
  obtain ⟨nesting, rfl⟩ := Nat.exists_eq_add_of_le' deep
  have found := reads (0 :: tail)
  simp [state, word, List.append_assoc, found]

private theorem states_read {depth : Nat} {items : List (List Scalar)}
    (good : ∀ item ∈ items, ReadsState ctx env depth item) :
    ∀ words, Evaluates ctx env items.flatten words → ∃ values,
      ∀ nesting, depth ≤ nesting → Reads (many (state nesting) items.length) words values := by
  induction items with
  | nil =>
    intro words evaluated
    cases evaluates_nil.mp evaluated
    exact ⟨[], fun _ _ => many_nil⟩
  | cons item items ih =>
    intro words evaluated
    obtain ⟨first, rest, one, more, rfl⟩ := evaluates_append.mp evaluated
    obtain ⟨value, _, reads⟩ := good item (List.mem_cons_self ..) first one
    obtain ⟨values, others⟩ := ih (fun item inside => good item (List.mem_cons_of_mem _ inside)) rest more
    exact ⟨value :: values, fun nesting deep => many_cons (reads nesting deep) (others nesting deep)⟩

theorem state_array (modulus : ctx.modulus = Field.modulus) {depth : Nat} {items : List (List Scalar)}
    (few : items.length ≤ 16) (long : depth ≤ items.flatten.length)
    (good : ∀ item ∈ items, ReadsState ctx env depth item) :
    ReadsState ctx env (depth + 1) (.native (3 + items.length * 16) :: items.flatten) := by
  intro words evaluated
  obtain ⟨tag, rest, one, more, rfl⟩ := evaluates_cons.mp evaluated
  obtain ⟨rfl, _⟩ := native_eval modulus one
  obtain ⟨values, reads⟩ := states_read good rest more
  have size : rest.length = items.flatten.length := by
    clear one evaluated reads
    generalize items.flatten = fields at more
    induction fields generalizing rest with
    | nil => simp [evaluates_nil.mp more]
    | cons field fields ih =>
      obtain ⟨_, rest, _, others, rfl⟩ := evaluates_cons.mp more
      simp [ih rest others]
  refine ⟨.array values, by simp only [List.length_cons]; omega, fun nesting deep tail => ?_⟩
  obtain ⟨nesting, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 depth) deep)
  have tag : (3 + items.length * 16) % 16 = 3 := by omega
  have count : (3 + items.length * 16) / 16 = items.length := by omega
  have found := reads nesting (by omega) tail
  simp [state, word, tag, count, few, found, show 3 + items.length * 16 < 2 ^ 32 by omega]

theorem push_state_reads (modulus : ctx.modulus = Field.modulus) (storage : Bool) {depth : Nat}
    {fields : List Scalar} (good : ReadsState ctx env depth fields) :
    ReadsAs ctx env instruction (.native (if storage then 0x11 else 0x10) :: fields) := by
  intro words evaluated
  obtain ⟨tag, rest, one, more, rfl⟩ := evaluates_cons.mp evaluated
  obtain ⟨rfl, _⟩ := native_eval modulus one
  obtain ⟨value, long, reads⟩ := good rest more
  refine ⟨.push storage value, fun tail => ?_⟩
  have found := reads (rest.length + tail.length) (by omega) tail
  cases storage <;> simp [instruction, word, operands, found, List.length_append]

end Noctium.Verification.LedgerInstructionGroups
