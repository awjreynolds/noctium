import Noctium.Backend.Zkir.Scalars

namespace Noctium.Backend.Zkir

open Lean
open Internal
open Noctium.Zkir (Atom Digest Gate Lane WrittenRow)

theorem Internal.cachedScalarOutput_preservesOutputCapacityFrame
    (key : ExpressionKey) (row : String → WrittenRow)
    (outputCount : ∀ output, (row output).outputs.length = 1) :
    PreservesOutputCapacityFrame (do
      if let some existing := (← get).expressions.lookup key then return existing
      let output ← fresh
      emit (row output)
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output) := by
  intro state
  cases hit : state.expressions.lookup key with
  | some existing =>
    simp [hit, StateT.run_bind, StateT.run_get, StateT.run_pure]
    exact OutputCapacityFrame.refl state
  | none =>
    simp [hit, fresh, emit, StateT.run_bind, StateT.run_get,
      StateT.run_modify, StateT.run_set]
    let output := "%v" ++ state.next.repr
    let emitted := Emitted.row (row output)
    change OutputCapacityFrame state {state with
      next := state.next + 1
      rows := state.rows.push emitted
      expressions := (key, output) :: state.expressions}
    refine OutputCapacityFrame.of_instruction_push emitted (by simp) rfl ?_
    change state.next + 1 - state.next ≤ Native.outputDefinitionsInInstruction (row output).write
    rw [show Native.outputDefinitionsInInstruction (row output).write = 1 by
      rw [written_outputs, outputCount]]
    omega

theorem Internal.cachedScalarOutput_match_preservesOutputCapacityFrame
    (key : ExpressionKey) (row : String → WrittenRow)
    (outputCount : ∀ output, (row output).outputs.length = 1) :
    PreservesOutputCapacityFrame (do
      match (← get).expressions.lookup key with
      | some existing => pure existing
      | none => do
        let output ← fresh
        emit (row output)
        modify fun state => {state with expressions := (key, output) :: state.expressions}
        pure output) := by
  intro state
  have frame := cachedScalarOutput_preservesOutputCapacityFrame key row outputCount state
  cases hit : state.expressions.lookup key with
  | some existing => simpa [hit, StateT.run_bind, StateT.run_get, StateT.run_pure] using frame
  | none => simpa [hit, StateT.run_bind, StateT.run_get, StateT.run_pure] using frame

theorem Internal.cachedScalarOutput_match_bind_preservesOutputCapacityFrame
    (key : ExpressionKey) (row : String → WrittenRow)
    (outputCount : ∀ output, (row output).outputs.length = 1)
    (next : String → LowerM α) (nextFrame : ∀ output, PreservesOutputCapacityFrame (next output)) :
    PreservesOutputCapacityFrame (do
      let value ← match (← get).expressions.lookup key with
        | some existing => pure existing
        | none => do
          let output ← fresh
          emit (row output)
          modify fun state => {state with expressions := (key, output) :: state.expressions}
          pure output
      next value) := by
  intro state
  have frame := bind_preservesOutputCapacityFrame _ next
    (cachedScalarOutput_match_preservesOutputCapacityFrame key row outputCount) nextFrame state
  cases hit : state.expressions.lookup key <;>
    simpa [hit, StateT.run_bind, StateT.run_get, StateT.run_pure] using frame

theorem ordinaryBinary_preservesOutputCapacityFrame (op : Binary) (left right : String) :
    PreservesOutputCapacityFrame (binary op left right) := by
  unfold binary
  apply cachedScalarOutput_preservesOutputCapacityFrame
  exact fun _ => by cases op <;> rfl

theorem Internal.scalePackedBytes_preservesOutputCapacityFrame (zeroCount : Nat)
    (value : String) : PreservesOutputCapacityFrame (scalePackedBytes zeroCount value) := by
  by_cases skip : zeroCount == 0 || value == "0x00"
  · simp [scalePackedBytes, skip]
    exact pure_preservesOutputCapacityFrame value
  · simp [scalePackedBytes, skip]
    exact ordinaryBinary_preservesOutputCapacityFrame .mul
      (fieldImmediate (256 ^ zeroCount % nativeModulus)) value

theorem ordinaryUnary_preservesOutputCapacityFrame (op : Unary) (operand : String) :
    PreservesOutputCapacityFrame (unary op operand) := by
  unfold unary
  apply cachedScalarOutput_preservesOutputCapacityFrame
  exact fun _ => by cases op <;> rfl

theorem copyVal_preservesOutputCapacityFrame (operand : String) :
    PreservesOutputCapacityFrame (unary .copy operand) := by
  unfold unary
  apply cachedScalarOutput_preservesOutputCapacityFrame
  exact fun _ => rfl

theorem Internal.binaryAdd_preservesOutputCapacityFrame (left right : String) :
    PreservesOutputCapacityFrame (binary .add left right) :=
  ordinaryBinary_preservesOutputCapacityFrame .add left right

theorem nativeAdd_preservesOutputCapacityFrame (leftIsZero rightIsZero : Bool)
    (left right : String) :
    PreservesOutputCapacityFrame (nativeAdd leftIsZero rightIsZero left right) := by
  cases leftIsZero <;> cases rightIsZero <;>
    simp [nativeAdd, pure_preservesOutputCapacityFrame,
      binaryAdd_preservesOutputCapacityFrame]

theorem Internal.freshList_state (items : List α) (state : LowerState) :
    ((items.mapM (fun _ => fresh) : LowerM (List String)).run state).2 =
      {state with next := state.next + items.length} := by
  induction items generalizing state with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.mapM_cons, StateT.run_bind, fresh,
      StateT.run_get, StateT.run_set]
    change (StateT.run (List.mapM (fun _ => fresh) rest)
      {state with next := state.next + 1}).2 = _
    rw [ih]
    simp [List.length_cons, Nat.add_comm, Nat.add_left_comm]

theorem Internal.freshList_length (items : List α) (state : LowerState) :
    ((items.mapM (fun _ => fresh) : LowerM (List String)).run state).1.length =
      items.length := by
  induction items generalizing state with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.mapM_cons, StateT.run_bind, fresh,
      StateT.run_get, StateT.run_set]
    change ((toString "%v" ++ state.next.repr) ::
      (StateT.run (List.mapM (fun _ => fresh) rest)
        {state with next := state.next + 1}).1).length = _
    rw [List.length_cons, ih]
    simp

theorem Internal.freshEmit_bind_preservesOutputCapacityFrame
    (row : String → WrittenRow)
    (outputCount : ∀ output, (row output).outputs.length = 1)
    (next : String → LowerM α)
    (nextFrame : ∀ output, PreservesOutputCapacityFrame (next output)) :
    PreservesOutputCapacityFrame (do
      let output ← fresh
      emit (row output)
      next output) := by
  intro state
  let output := "%v" ++ state.next.repr
  let emitted := Emitted.row (row output)
  let after : LowerState :=
    {state with next := state.next + 1, rows := state.rows.push emitted}
  have frame : OutputCapacityFrame state after := by
    apply OutputCapacityFrame.of_instruction_push emitted (by simp [after]) rfl
    change state.next + 1 - state.next ≤ Native.outputDefinitionsInInstruction (row output).write
    simp [written_outputs, outputCount]
  exact frame.trans (nextFrame output after)

private theorem cachedOr_preservesOutputCapacityFrame
    (key : ExpressionKey) (allocate : LowerM String)
    (allocateFrame : PreservesOutputCapacityFrame allocate) :
    PreservesOutputCapacityFrame (do
      if let some existing := (← get).expressions.lookup key then return existing
      allocate) := by
  intro state
  cases hit : state.expressions.lookup key with
  | some existing =>
    simp [StateT.run_bind, StateT.run_get, StateT.run_pure, hit]
    exact OutputCapacityFrame.refl state
  | none =>
    simpa [StateT.run_bind, StateT.run_get, hit] using allocateFrame state

private theorem lowerTypedBoolConstant_preservesOutputCapacityFrame (value : Bool) :
    PreservesOutputCapacityFrame (lowerTypedBoolConstant value) := by
  unfold lowerTypedBoolConstant
  apply cachedScalarOutput_preservesOutputCapacityFrame
  exact fun _ => rfl

private theorem lowerNativeToBool_preservesOutputCapacityFrame (value : String) :
    PreservesOutputCapacityFrame (lowerNativeToBool value) := by
  unfold lowerNativeToBool
  apply cachedOr_preservesOutputCapacityFrame
  apply bind_preservesOutputCapacityFrame _ _ (lowerTypedBoolConstant_preservesOutputCapacityFrame true)
  intro yes
  apply bind_preservesOutputCapacityFrame _ _ (lowerTypedBoolConstant_preservesOutputCapacityFrame false)
  intro no
  refine freshEmit_bind_preservesOutputCapacityFrame (fun output => .select value yes no output) ?_ _ ?_
  · exact fun _ => rfl
  · intro output state
    exact OutputCapacityFrame.of_sameInstructions rfl rfl

theorem Internal.lowerBoolGate_preservesOutputCapacityFrame (kind : Gate) (left right : String) :
    PreservesOutputCapacityFrame (lowerBoolGate kind left right) := by
  unfold lowerBoolGate
  apply bind_preservesOutputCapacityFrame _ _ (lowerNativeToBool_preservesOutputCapacityFrame left)
  intro leftBool
  apply bind_preservesOutputCapacityFrame _ _ (lowerNativeToBool_preservesOutputCapacityFrame right)
  intro rightBool
  apply cachedOr_preservesOutputCapacityFrame
  refine freshEmit_bind_preservesOutputCapacityFrame (.gate kind [leftBool, rightBool]) ?_ _ ?_
  · exact fun _ => rfl
  · intro result
    refine freshEmit_bind_preservesOutputCapacityFrame (fun output => .encode result [output])
      (fun _ => rfl) _ ?_
    intro output state
    exact OutputCapacityFrame.of_sameInstructions rfl rfl

theorem Internal.selectOperands_preservesOutputCapacityFrame (bit yes no : String) :
    PreservesOutputCapacityFrame (selectOperands bit yes no) := by
  by_cases equal : yes == no
  · simp [selectOperands, equal]
    exact pure_preservesOutputCapacityFrame yes
  · simp only [selectOperands, equal, Bool.false_eq_true, ↓reduceIte]
    apply cachedScalarOutput_preservesOutputCapacityFrame
    exact fun _ => rfl

end Noctium.Backend.Zkir
