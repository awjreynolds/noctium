import Noctium.Backend.Zkir.Rewrites
import Noctium.Backend.Zkir.Outputs

namespace Noctium.Backend.Zkir

open Lean
open Internal
open Noctium.Zkir (WrittenRow)

/-- ZKIR field immediates use little-endian bytes, including leading zero bytes. -/
def fieldImmediate (n : Nat) : String :=
  "0x" ++ go n (n.log2 / 8 + 1)
where
  go (n : Nat) : Nat → String
    | 0 => ""
    | fuel + 1 =>
      let byte := n % 256
      let digits := "0123456789abcdef".toList.toArray
      String.singleton digits[byte / 16]! ++ String.singleton digits[byte % 16]! ++
        go (n / 256) fuel

/-- CSE compares actual opcode, ordered operands and optional hash domain.
Structural keys make cache-hit meaning available to kernel proofs. -/
abbrev ExpressionKey := String × List String × Option Nat

/-- Byte leaves and encoded chunks must remain distinct, including Bytes1. -/
structure ByteOperands where
  values : List String
  packed : Bool := false

structure LowerState where
  next : Nat := 0
  rows : Array Emitted := #[]
  expressions : List (ExpressionKey × String) := []
  aliases : List (String × String) := []
  byteAliases : List (String × ByteOperands) := []
  pointCoordinates : List (String × (String × String)) := []

def LowerState.instructions (state : LowerState) : Array Json := state.rows.map Emitted.write

@[simp] theorem LowerState.instructions_empty : ({} : LowerState).instructions = #[] := by
  simp [LowerState.instructions]

theorem LowerState.instructions_push (state : LowerState) (row : Emitted) :
    {state with rows := state.rows.push row}.instructions = state.instructions.push row.write :=
  Array.map_push

/-- Count the result names described by this state's actual native instructions.
This stays derived from the emitted vector, rather than a second mutable counter. -/
def LowerState.outputDefinitions (state : LowerState) : Nat :=
  Native.outputDefinitionsInInstructions state.instructions.toList

private theorem outputDefinitionsInInstructions_append (first second : List Json) :
    Native.outputDefinitionsInInstructions (first ++ second) =
      Native.outputDefinitionsInInstructions first +
        Native.outputDefinitionsInInstructions second := by
  induction first with
  | nil => simp [Native.outputDefinitionsInInstructions]
  | cons instruction rest ih =>
    simp [Native.outputDefinitionsInInstructions, ih, Nat.add_assoc]

theorem LowerState.outputDefinitions_push (state : LowerState) (row : Emitted) :
    ({state with rows := state.rows.push row}).outputDefinitions =
      state.outputDefinitions + Native.outputDefinitionsInInstruction row.write := by
  simp only [LowerState.outputDefinitions, LowerState.instructions_push, Array.toList_push]
  rw [outputDefinitionsInInstructions_append]
  rfl

/-- A lowering step allocates no more fresh SSA names than the output slots in
its actual emitted native instructions. -/
structure OutputCapacityFrame (before after : LowerState) : Prop where
  next : before.next ≤ after.next
  definitions : before.outputDefinitions + (after.next - before.next) ≤
    after.outputDefinitions

theorem OutputCapacityFrame.refl (state : LowerState) :
    OutputCapacityFrame state state := by
  constructor <;> simp

theorem OutputCapacityFrame.trans {before middle after : LowerState}
    (first : OutputCapacityFrame before middle)
    (second : OutputCapacityFrame middle after) :
    OutputCapacityFrame before after := by
  rcases first with ⟨firstNext, firstDefinitions⟩
  rcases second with ⟨secondNext, secondDefinitions⟩
  constructor <;> omega

theorem Internal.OutputCapacityFrame.of_instruction_push
    {before after : LowerState} (emitted : Emitted)
    (next : before.next ≤ after.next)
    (rows : after.rows = before.rows.push emitted)
    (definitions : after.next - before.next ≤
      Native.outputDefinitionsInInstruction emitted.write) :
    OutputCapacityFrame before after := by
  constructor
  · exact next
  · change before.outputDefinitions + (after.next - before.next) ≤ after.outputDefinitions
    have instructions : after.instructions = before.instructions.push emitted.write := by
      simp only [LowerState.instructions, rows, Array.map_push]
    unfold LowerState.outputDefinitions at *
    rw [instructions, Array.toList_push, outputDefinitionsInInstructions_append]
    simp only [Native.outputDefinitionsInInstructions]
    omega

theorem Internal.OutputCapacityFrame.of_sameInstructions {before after : LowerState}
    (next : before.next = after.next)
    (rows : before.rows = after.rows) : OutputCapacityFrame before after := by
  constructor
  · omega
  · unfold LowerState.outputDefinitions LowerState.instructions
    rw [rows, next]
    simp

def PreservesOutputCapacityFrame (operation : StateM LowerState α) : Prop :=
  ∀ state, OutputCapacityFrame state (operation.run state).2

theorem modify_preservesOutputCapacityFrame (update : LowerState → LowerState)
    (next : ∀ state, (update state).next = state.next)
    (rows : ∀ state, (update state).rows = state.rows) :
    PreservesOutputCapacityFrame (modify update) := by
  intro state
  change OutputCapacityFrame state (update state)
  constructor
  · rw [next state]
    exact Nat.le_refl _
  · change state.outputDefinitions + ((update state).next - state.next) ≤
      (update state).outputDefinitions
    rw [next state, Nat.sub_self]
    unfold LowerState.outputDefinitions LowerState.instructions
    rw [rows state]
    omega

theorem pure_preservesOutputCapacityFrame (value : α) :
    PreservesOutputCapacityFrame (pure value) := by
  intro state
  exact OutputCapacityFrame.refl state

theorem bind_preservesOutputCapacityFrame (first : StateM LowerState α)
    (next : α → StateM LowerState β)
    (firstFrame : PreservesOutputCapacityFrame first)
    (nextFrame : ∀ value, PreservesOutputCapacityFrame (next value)) :
    PreservesOutputCapacityFrame (first >>= next) := by
  intro state
  change OutputCapacityFrame state ((next (first.run state).1).run (first.run state).2).2
  exact (firstFrame state).trans (nextFrame _ _)

theorem Internal.forIn_preservesOutputCapacityFrame (items : List α) (initial : β)
    (body : α → β → StateM LowerState (ForInStep β))
    (preserves : ∀ item accumulator, PreservesOutputCapacityFrame (body item accumulator)) :
    PreservesOutputCapacityFrame (forIn items initial body) := by
  induction items generalizing initial with
  | nil => exact pure_preservesOutputCapacityFrame _
  | cons item rest ih =>
    rw [List.forIn_cons]
    apply bind_preservesOutputCapacityFrame _ _ (preserves item initial)
    intro step
    cases step with
    | done result => exact pure_preservesOutputCapacityFrame _
    | yield result => exact ih result

theorem forIn_preservesOutputCapacityFrame_of_mem (items : List α) (initial : β)
    (body : α → β → StateM LowerState (ForInStep β))
    (preserves : ∀ item ∈ items, ∀ accumulator,
      PreservesOutputCapacityFrame (body item accumulator)) :
    PreservesOutputCapacityFrame (forIn items initial body) := by
  induction items generalizing initial with
  | nil => exact pure_preservesOutputCapacityFrame _
  | cons item rest ih =>
    rw [List.forIn_cons]
    apply bind_preservesOutputCapacityFrame _ _
      (preserves item (by simp) initial)
    intro step
    cases step with
    | done result => exact pure_preservesOutputCapacityFrame _
    | yield result =>
      exact ih result (fun value member => preserves value (List.mem_cons_of_mem _ member))

theorem OutputCapacityFrame.next_le_outputDefinitions
    {before after : LowerState} (frame : OutputCapacityFrame before after)
    (beforeBound : before.next ≤ before.outputDefinitions) :
    after.next ≤ after.outputDefinitions := by
  rcases frame with ⟨next, definitions⟩
  omega

/-- Apply the producer's checked output-capacity bound to a state reached from
the empty allocator state. The producer's instruction-count cap remains the
source of `capacity`, while this frame accounts for generated SSA names. -/
theorem OutputCapacityFrame.next_le_producerCapacity
    {after : LowerState} (frame : OutputCapacityFrame {} after)
    (capacity : after.outputDefinitions ≤ Native.maxInstructions * Native.maxVectorLength) :
    after.next ≤ Native.maxInstructions * Native.maxVectorLength := by
  have names := frame.next_le_outputDefinitions (by simp [LowerState.outputDefinitions])
  exact Nat.le_trans names capacity

abbrev Internal.LowerM := StateM LowerState

def emit (row : WrittenRow) : LowerM Unit :=
  modify fun s => { s with rows := s.rows.push (.row row) }

theorem emit_preservesOutputCapacityFrame (row : WrittenRow) :
    PreservesOutputCapacityFrame (emit row) := by
  intro state
  apply OutputCapacityFrame.of_instruction_push (.row row)
  · change state.next ≤ state.next
    exact Nat.le_refl _
  · rfl
  · change state.next - state.next ≤ Native.outputDefinitionsInInstruction row.write
    omega

/-- Keep the state-only lowering monad total. The mandatory native validator refuses this
instruction, and `loweringRefusal?` gives its message to the author. -/
def Internal.rejectLowering (message : String) : LowerM Unit :=
  modify fun s => { s with rows := s.rows.push (.refusal message) }

theorem Internal.rejectLowering_preservesOutputCapacityFrame (message : String) :
    PreservesOutputCapacityFrame (rejectLowering message) := by
  intro state
  apply OutputCapacityFrame.of_instruction_push (.refusal message)
  · change state.next ≤ state.next
    exact Nat.le_refl _
  · rfl
  · change state.next - state.next ≤ _
    omega

def fresh : LowerM String := do
  let s ← get
  set { s with next := s.next + 1 }
  return s!"%v{s.next}"

inductive Binary where | add | mul | testEq deriving DecidableEq

def Binary.name : Binary → String
  | .add => "add" | .mul => "mul" | .testEq => "test_eq"

def Binary.row (op : Binary) (a b output : String) : WrittenRow :=
  match op with
  | .add => .add a b output
  | .mul => .mul a b output
  | .testEq => .testEq a b output

theorem Binary.row_write (op : Binary) (a b output : String) : (op.row a b output).write =
    instruction op.name [("a", toJson a), ("b", toJson b), ("output", toJson output)] := by
  cases op <;> rfl

def binary (op : Binary) (a b : String) : LowerM String := do
  let key : ExpressionKey := (op.name, [a, b], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit (op.row a b output)
  modify fun s => {s with expressions := (key, output) :: s.expressions}
  return output

/-- Lower Native addition while retaining both operands' eager lowering effects.
Literal-zero operands need no ZKIR `add` instruction. -/
def nativeAdd (leftIsZero rightIsZero : Bool) (left right : String) : LowerM String :=
  if leftIsZero then pure right else if rightIsZero then pure left else binary .add left right

inductive Unary where | neg | inv | not | copy deriving DecidableEq

def Unary.name : Unary → String
  | .neg => "neg" | .inv => "inv" | .not => "not" | .copy => "copy"

def Unary.field : Unary → String
  | .copy => "val"
  | .neg | .inv | .not => "a"

def Unary.row (op : Unary) (a output : String) : WrittenRow :=
  match op with
  | .neg => .neg a output
  | .inv => .inv a output
  | .not => .not a output
  | .copy => .copy a output

theorem Unary.row_write (op : Unary) (a output : String) : (op.row a output).write =
    instruction op.name [(op.field, toJson a), ("output", toJson output)] := by
  cases op <;> rfl

def unary (op : Unary) (a : String) : LowerM String := do
  let key : ExpressionKey := (op.name, [a], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit (op.row a output)
  modify fun s => {s with expressions := (key, output) :: s.expressions}
  return output

def copyByteOperand (value : String) : LowerM String :=
  if value.startsWith "0x" then pure value else unary .copy value

/-- less_than assumes bounded operands. Range-check the value first and only
compare against a constant fitting the same width. Power-of-two limits need no comparison. -/
def constrainUnsigned (maximum : Nat) (value : String) : LowerM Unit := do
  if maximum == 0 then
    emit (.equal value "0x00")
  else
    let bits := maximum.log2 + 1
    emit (.bits value bits)
    unless maximum + 1 == 2 ^ bits do
      let output ← fresh
      emit (.lessThan value (fieldImmediate (maximum + 1)) bits output)
      emit (.assert output)

/-- Lower bounded unsigned addition. The output keeps the source sum bound even
when a literal-zero operand lets the arithmetic instruction disappear. -/
def nativeUIntAdd (maximum : Nat) (leftIsZero rightIsZero : Bool)
    (left right : String) : LowerM String := do
  let output ← nativeAdd leftIsZero rightIsZero left right
  constrainUnsigned maximum output
  pure output

def constrainType (ty : Ty) (value : String) : LowerM Unit :=
  match ty with
  | .native => pure ()
  | .bool => emit (.boolean value)
  | .uint maximum => constrainUnsigned maximum value
  | .bytes _ => rejectLowering "Bytes32 must be expanded into byte inputs"
  | .opaqueBytes => pure ()
  | .opaqueString => pure ()
  | .jubjubScalar | .jubjubPoint | .foreign _ => rejectLowering "opaque values require their typed input bridge"

end Noctium.Backend.Zkir
