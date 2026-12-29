import Noctium.Verification.LedgerInstructionGroups
import Noctium.Verification.LedgerInstructionUnique

namespace Noctium.Verification.LedgerInstructionValue

open LedgerInstruction LedgerInstructionCells LedgerInstructionFields LedgerInstructionUnique
  LedgerInstructionGroups EvaluatedBounds
open Backend.Impact (Scalar)

variable {α β : Type}

def cellValue (read : α → Except String β) (value : Cell α) : Except String (Cell β) :=
  value.mapM fun atom => do pure ⟨atom.alignment, ← atom.words.mapM read⟩

mutual
def stateValue (read : α → Except String β) : State α → Except String (State β)
  | .null => pure .null
  | .cell value => do pure (.cell (← cellValue read value))
  | .emptyMap => pure .emptyMap
  | .nullEntry key => do pure (.nullEntry (← cellValue read key))
  | .blankTree height => pure (.blankTree height)
  | .array items => do pure (.array (← itemValues read items))

def itemValues (read : α → Except String β) : List (State α) → Except String (List (State β))
  | [] => pure []
  | item :: items => do pure ((← stateValue read item) :: (← itemValues read items))
end

def keyValue (read : α → Except String β) : Key α → Except String (Key β)
  | .stack => pure .stack
  | .value value => do pure (.value (← cellValue read value))

def valueOf (read : α → Except String β) : Instruction α → Except String (Instruction β)
  | .lt => pure .lt
  | .eq => pure .eq
  | .type => pure .type
  | .size => pure .size
  | .new => pure .new
  | .and => pure .and
  | .or => pure .or
  | .neg => pure .neg
  | .log => pure .log
  | .root => pure .root
  | .pop => pure .pop
  | .popeq cached result => do pure (.popeq cached (← cellValue read result))
  | .addi immediate => do pure (.addi (← read immediate))
  | .subi immediate => do pure (.subi (← read immediate))
  | .push storage value => do pure (.push storage (← stateValue read value))
  | .branch skip => pure (.branch skip)
  | .jmp skip => pure (.jmp skip)
  | .add => pure .add
  | .sub => pure .sub
  | .concat cached size => pure (.concat cached size)
  | .member => pure .member
  | .rem cached => pure (.rem cached)
  | .dup depth => pure (.dup depth)
  | .swap depth => pure (.swap depth)
  | .idx cached pushPath path => do pure (.idx cached pushPath (← path.mapM (keyValue read)))
  | .ins cached levels => pure (.ins cached levels)
  | .checkpoint => pure .checkpoint

variable {ctx : EvalContext} {env : EvalEnv}

def Ready (ctx : EvalContext) (env : EvalEnv) (atom : Atom Scalar) : Prop :=
  ∀ words, Evaluates ctx env atom.words words → AtomShaped ⟨atom.alignment, words⟩

private abbrev evaluate (ctx : EvalContext) (env : EvalEnv) : Scalar → Except String Nat := (·.eval ctx env)

private theorem okay_bind {first : Except String α} {next : α → Except String β} {value : α} {result : β}
    (one : first = .ok value) (two : next value = .ok result) : (first >>= next) = .ok result :=
  bind_ok.mpr ⟨value, one, two⟩

theorem evaluates_length {fields : List Scalar} {words : List Nat} (same : Evaluates ctx env fields words) :
    words.length = fields.length := by
  induction fields generalizing words with
  | nil => cases evaluates_nil.mp same; rfl
  | cons field fields ih =>
    obtain ⟨_, _, _, more, rfl⟩ := evaluates_cons.mp same
    simp [ih more]

theorem ready_of {atom : Atom Scalar} (shaped : AtomShaped atom) : Ready ctx env atom :=
  fun _ evaluated => ⟨(evaluates_length evaluated).trans shaped.1, shaped.2⟩

private theorem payload_value {cell : Cell Scalar} {words : List Nat}
    (same : Evaluates ctx env (cell.flatMap (·.words)) words) :
    ∃ value, cellValue (evaluate ctx env) cell = .ok value ∧ words = value.flatMap (·.words) ∧
      value.map (·.alignment) = cell.map (·.alignment) ∧
      ((∀ atom ∈ cell, Ready ctx env atom) → ∀ atom ∈ value, AtomShaped atom) := by
  induction cell generalizing words with
  | nil =>
    cases evaluates_nil.mp same
    exact ⟨[], rfl, rfl, rfl, fun _ => List.forall_mem_nil _⟩
  | cons atom cell ih =>
    obtain ⟨first, rest, one, more, rfl⟩ := evaluates_append.mp same
    obtain ⟨value, evaluated, rfl, aligned, shaped⟩ := ih more
    refine ⟨⟨atom.alignment, first⟩ :: value, ?_, rfl, by simp [aligned], fun ready => ?_⟩
    · rw [cellValue, List.mapM_cons]
      exact okay_bind (okay_bind one rfl) (okay_bind evaluated rfl)
    · exact List.forall_mem_cons.mpr ⟨ready atom (List.mem_cons_self ..) first one,
        shaped fun other inside => ready other (List.mem_cons_of_mem _ inside)⟩

theorem cell_value (modulus : ctx.modulus = Field.modulus) {cell : Cell Scalar} {words : List Nat}
    (same : Evaluates ctx env (cellFields .native cell) words) :
    ∃ value, cellValue (evaluate ctx env) cell = .ok value ∧ words = cellFields id value ∧
      (CellShaped (Ready ctx env) cell → CellShaped AtomShaped value) := by
  obtain ⟨front, rest, counted, filled, rfl⟩ := evaluates_append.mp same
  obtain ⟨count, tags, one, tagged, rfl⟩ := evaluates_cons.mp counted
  obtain ⟨rfl, _⟩ := native_eval modulus one
  rw [show cell.map (Expr.native <| tag ·.alignment) = (cell.map (tag ·.alignment)).map Expr.native by
    simp] at tagged
  obtain rfl := evaluates_literals modulus tagged
  obtain ⟨value, evaluated, rfl, aligned, shaped⟩ := payload_value filled
  have length : value.length = cell.length := by simpa using congrArg List.length aligned
  have tags : value.map (tag ·.alignment) = cell.map (tag ·.alignment) := by
    simpa [Function.comp_def] using congrArg (List.map tag) aligned
  refine ⟨value, evaluated, ?_, fun good => ⟨length ▸ good.1, shaped good.2⟩⟩
  simp [cellFields, length, tags]

private theorem literal {number : Nat} {fields : List Scalar} {words : List Nat}
    (modulus : ctx.modulus = Field.modulus) (same : Evaluates ctx env (.native number :: fields) words) :
    ∃ rest, words = number :: rest ∧ Evaluates ctx env fields rest := by
  obtain ⟨_, rest, one, more, rfl⟩ := evaluates_cons.mp same
  obtain ⟨rfl, _⟩ := native_eval modulus one
  exact ⟨rest, rfl, more⟩

mutual
theorem state_value (modulus : ctx.modulus = Field.modulus) (state : State Scalar) (words : List Nat)
    (same : Evaluates ctx env (stateFields .native state) words) :
    ∃ value, stateValue (evaluate ctx env) state = .ok value ∧ words = stateFields id value ∧
      (StateShaped (Ready ctx env) state → StateShaped AtomShaped value) := by
  match state with
  | .null =>
    obtain ⟨_, rfl, more⟩ := literal modulus same
    cases evaluates_nil.mp more
    exact ⟨.null, rfl, rfl, id⟩
  | .emptyMap =>
    obtain ⟨_, rfl, more⟩ := literal modulus same
    cases evaluates_nil.mp more
    exact ⟨.emptyMap, rfl, rfl, id⟩
  | .blankTree height =>
    obtain ⟨_, rfl, more⟩ := literal modulus same
    cases evaluates_nil.mp more
    exact ⟨.blankTree height, rfl, rfl, id⟩
  | .cell cell =>
    obtain ⟨_, rfl, more⟩ := literal modulus same
    obtain ⟨value, evaluated, rfl, shaped⟩ := cell_value modulus more
    exact ⟨.cell value, okay_bind evaluated rfl, rfl, shaped⟩
  | .nullEntry cell =>
    obtain ⟨_, rfl, joined⟩ := literal modulus same
    obtain ⟨first, rest, entry, ended, rfl⟩ := evaluates_append.mp joined
    obtain ⟨value, evaluated, rfl, shaped⟩ := cell_value modulus entry
    obtain ⟨_, rfl, final⟩ := literal modulus ended
    cases evaluates_nil.mp final
    exact ⟨.nullEntry value, okay_bind evaluated rfl, rfl, shaped⟩
  | .array items =>
    obtain ⟨_, rfl, more⟩ := literal modulus same
    obtain ⟨values, evaluated, rfl, length, shaped⟩ := items_value modulus items _ more
    exact ⟨.array values, okay_bind evaluated rfl, by simp [stateFields, length], shaped⟩

theorem items_value (modulus : ctx.modulus = Field.modulus) (items : List (State Scalar)) (words : List Nat)
    (same : Evaluates ctx env (itemFields .native items) words) :
    ∃ values, itemValues (evaluate ctx env) items = .ok values ∧ words = itemFields id values ∧
      values.length = items.length ∧
      (ItemsShaped (Ready ctx env) items → ItemsShaped AtomShaped values) := by
  match items with
  | [] =>
    cases evaluates_nil.mp same
    exact ⟨[], rfl, rfl, rfl, id⟩
  | item :: items =>
    obtain ⟨first, rest, one, more, rfl⟩ := evaluates_append.mp same
    obtain ⟨value, evaluated, rfl, shaped⟩ := state_value modulus item _ one
    obtain ⟨values, others, rfl, length, all⟩ := items_value modulus items _ more
    exact ⟨value :: values, okay_bind evaluated (okay_bind others rfl), rfl, by simp [length],
      fun good => ⟨shaped good.1, all good.2⟩⟩
end

private theorem key_value (modulus : ctx.modulus = Field.modulus) {key : Key Scalar} {words : List Nat}
    (same : Evaluates ctx env (keyFields .native key) words) :
    ∃ value, keyValue (evaluate ctx env) key = .ok value ∧ words = keyFields id value ∧
      (KeyShaped (Ready ctx env) key → KeyShaped AtomShaped value) := by
  cases key with
  | stack =>
    obtain ⟨_, rfl, more⟩ := literal modulus same
    cases evaluates_nil.mp more
    exact ⟨.stack, rfl, rfl, id⟩
  | value cell =>
    obtain ⟨value, evaluated, rfl, shaped⟩ := cell_value modulus same
    exact ⟨.value value, okay_bind evaluated rfl, rfl, shaped⟩

private theorem path_value (modulus : ctx.modulus = Field.modulus) {path : List (Key Scalar)} {words : List Nat}
    (same : Evaluates ctx env (path.flatMap (keyFields .native)) words) :
    ∃ values, path.mapM (keyValue (evaluate ctx env)) = .ok values ∧
      words = values.flatMap (keyFields id) ∧ values.length = path.length ∧
      ((∀ key ∈ path, KeyShaped (Ready ctx env) key) → ∀ key ∈ values, KeyShaped AtomShaped key) := by
  induction path generalizing words with
  | nil =>
    cases evaluates_nil.mp same
    exact ⟨[], rfl, rfl, rfl, fun _ => List.forall_mem_nil _⟩
  | cons key path ih =>
    obtain ⟨first, rest, one, more, rfl⟩ := evaluates_append.mp same
    obtain ⟨value, evaluated, rfl, shaped⟩ := key_value modulus one
    obtain ⟨values, others, rfl, length, all⟩ := ih more
    refine ⟨value :: values, ?_, rfl, by simp [length], fun good => ?_⟩
    · rw [List.mapM_cons]
      exact okay_bind evaluated (okay_bind others rfl)
    · have ⟨head, tail⟩ := List.forall_mem_cons.mp good
      exact List.forall_mem_cons.mpr ⟨shaped head, all tail⟩

theorem instruction_value (modulus : ctx.modulus = Field.modulus) {meaning : Instruction Scalar}
    {words : List Nat} (same : Evaluates ctx env (fields .native meaning) words) :
    ∃ value, valueOf (evaluate ctx env) meaning = .ok value ∧ words = fields id value ∧
      (Shaped (Ready ctx env) meaning → Shaped AtomShaped value) := by
  cases meaning
  case popeq cached cell =>
    obtain ⟨_, rfl, more⟩ := literal modulus same
    obtain ⟨value, evaluated, rfl, shaped⟩ := cell_value modulus more
    exact ⟨.popeq cached value, okay_bind evaluated rfl, rfl, shaped⟩
  case push storage state =>
    obtain ⟨_, rfl, more⟩ := literal modulus same
    obtain ⟨value, evaluated, rfl, shaped⟩ := state_value modulus state _ more
    exact ⟨.push storage value, okay_bind evaluated rfl, rfl, shaped⟩
  case idx cached pushPath path =>
    obtain ⟨_, rfl, more⟩ := literal modulus same
    obtain ⟨values, evaluated, rfl, length, shaped⟩ := path_value modulus more
    refine ⟨.idx cached pushPath values, okay_bind evaluated rfl, by simp [fields, length], fun good => ?_⟩
    exact ⟨fun empty => good.1 (List.length_eq_zero_iff.mp (length ▸ empty ▸ rfl)),
      length ▸ good.2.1, shaped good.2.2⟩
  case addi immediate =>
    obtain ⟨_, rfl, more⟩ := literal modulus same
    obtain ⟨value, evaluated, rfl⟩ := evaluates_one.mp more
    exact ⟨.addi value, okay_bind evaluated rfl, rfl, id⟩
  case subi immediate =>
    obtain ⟨_, rfl, more⟩ := literal modulus same
    obtain ⟨value, evaluated, rfl⟩ := evaluates_one.mp more
    exact ⟨.subi value, okay_bind evaluated rfl, rfl, id⟩
  case branch | jmp | concat =>
    obtain ⟨_, rfl, more⟩ := literal modulus same
    obtain ⟨_, rfl, ended⟩ := literal modulus more
    cases evaluates_nil.mp ended
    exact ⟨_, rfl, rfl, id⟩
  all_goals
    obtain ⟨_, rfl, more⟩ := literal modulus same
    cases evaluates_nil.mp more
    exact ⟨_, rfl, rfl, id⟩

theorem reads_as_meant (modulus : ctx.modulus = Field.modulus) {meaning : Instruction Scalar}
    (shaped : Shaped (Ready ctx env) meaning) {words : List Nat}
    (same : Evaluates ctx env (fields .native meaning) words) {found : Instruction Nat}
    (read : ∀ tail, instruction (words ++ tail) = some (found, tail)) :
    valueOf (evaluate ctx env) meaning = .ok found := by
  obtain ⟨value, evaluated, rfl, good⟩ := instruction_value modulus same
  rw [(instruction_unique (good shaped) (read [])).1]
  exact evaluated

end Noctium.Verification.LedgerInstructionValue
