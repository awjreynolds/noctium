import Noctium.Backend.Zkir.Scalars

namespace Noctium.Backend.Zkir

open Lean
open Internal

private theorem nativeOutputDefinitionsInInstruction_single
    {value : Json} {opcode : String}
    (opcodeOk : Native.stringField value "op" = .ok opcode)
    (outputOk : (Native.stringField value "output").isOk = true)
    (ordinary : opcode ≠ "encode" ∧ opcode ≠ "bytes_into_natives" ∧
      opcode ≠ "into_coordinates") :
    Native.outputDefinitionsInInstruction value = 1 := by
  unfold Native.outputDefinitionsInInstruction
  rw [opcodeOk]
  simp [ordinary, outputOk]

theorem Internal.instruction_scalarOutputDefinitions
    (opcode : String) (fields : List (String × Json))
    (opcodeOk : Native.stringField (instruction opcode fields) "op" = .ok opcode)
    (ordinary : opcode ≠ "encode" ∧ opcode ≠ "bytes_into_natives" ∧
      opcode ≠ "into_coordinates")
    (outputOk : (Native.stringField (instruction opcode fields) "output").isOk = true) :
    Native.outputDefinitionsInInstruction (instruction opcode fields) = 1 := by
  exact nativeOutputDefinitionsInInstruction_single opcodeOk outputOk ordinary

theorem Internal.cachedScalarOutput_preservesOutputCapacityFrame
    (key : ExpressionKey) (opcode : String) (fields : String → List (String × Json))
    (outputCount : ∀ output,
      Native.outputDefinitionsInInstruction (instruction opcode (fields output)) = 1) :
    PreservesOutputCapacityFrame (do
      if let some existing := (← get).expressions.lookup key then return existing
      let output ← fresh
      emit opcode (fields output)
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
    let emitted := instruction opcode (fields output)
    change OutputCapacityFrame state {state with
      next := state.next + 1
      instructions := state.instructions.push emitted
      expressions := (key, output) :: state.expressions}
    refine OutputCapacityFrame.of_instruction_push emitted (by simp) rfl ?_
    change state.next + 1 - state.next ≤ Native.outputDefinitionsInInstruction emitted
    rw [show Native.outputDefinitionsInInstruction emitted = 1 from outputCount output]
    omega

theorem Internal.cachedScalarOutput_match_preservesOutputCapacityFrame
    (key : ExpressionKey) (opcode : String) (fields : String → List (String × Json))
    (outputCount : ∀ output,
      Native.outputDefinitionsInInstruction (instruction opcode (fields output)) = 1) :
    PreservesOutputCapacityFrame (do
      match (← get).expressions.lookup key with
      | some existing => pure existing
      | none => do
        let output ← fresh
        emit opcode (fields output)
        modify fun state => {state with expressions := (key, output) :: state.expressions}
        pure output) := by
  intro state
  have frame := cachedScalarOutput_preservesOutputCapacityFrame key opcode fields outputCount state
  cases hit : state.expressions.lookup key with
  | some existing => simpa [hit, StateT.run_bind, StateT.run_get, StateT.run_pure] using frame
  | none => simpa [hit, StateT.run_bind, StateT.run_get, StateT.run_pure] using frame

theorem Internal.cachedScalarOutput_match_bind_preservesOutputCapacityFrame
    (key : ExpressionKey) (opcode : String) (fields : String → List (String × Json))
    (outputCount : ∀ output,
      Native.outputDefinitionsInInstruction (instruction opcode (fields output)) = 1)
    (next : String → LowerM α) (nextFrame : ∀ output, PreservesOutputCapacityFrame (next output)) :
    PreservesOutputCapacityFrame (do
      let value ← match (← get).expressions.lookup key with
        | some existing => pure existing
        | none => do
          let output ← fresh
          emit opcode (fields output)
          modify fun state => {state with expressions := (key, output) :: state.expressions}
          pure output
      next value) := by
  intro state
  have frame := bind_preservesOutputCapacityFrame _ next
    (cachedScalarOutput_match_preservesOutputCapacityFrame key opcode fields outputCount) nextFrame state
  cases hit : state.expressions.lookup key <;>
    simpa [hit, StateT.run_bind, StateT.run_get, StateT.run_pure] using frame

theorem ordinaryBinary_preservesOutputCapacityFrame (opcode left right : String)
    (ordinary : opcode ≠ "encode" ∧ opcode ≠ "bytes_into_natives" ∧
      opcode ≠ "into_coordinates") :
    PreservesOutputCapacityFrame (binary opcode left right) := by
  unfold binary
  apply cachedScalarOutput_preservesOutputCapacityFrame
  intro output
  apply instruction_scalarOutputDefinitions _ _ _ ordinary _
  all_goals
    simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
    rfl

theorem Internal.scalePackedBytes_preservesOutputCapacityFrame (zeroCount : Nat)
    (value : String) : PreservesOutputCapacityFrame (scalePackedBytes zeroCount value) := by
  by_cases skip : zeroCount == 0 || value == "0x00"
  · simp [scalePackedBytes, skip]
    exact pure_preservesOutputCapacityFrame value
  · simp [scalePackedBytes, skip]
    exact ordinaryBinary_preservesOutputCapacityFrame "mul"
      (fieldImmediate (256 ^ zeroCount % nativeModulus)) value
      ⟨by decide, by decide, by decide⟩

theorem ordinaryUnary_preservesOutputCapacityFrame (opcode operand : String)
    (ordinary : opcode ≠ "encode" ∧ opcode ≠ "bytes_into_natives" ∧
      opcode ≠ "into_coordinates") :
    PreservesOutputCapacityFrame (unary opcode operand) := by
  unfold unary
  apply cachedScalarOutput_preservesOutputCapacityFrame
  intro output
  apply instruction_scalarOutputDefinitions _ _ _ ordinary _
  all_goals
    simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
    rfl

theorem copyVal_preservesOutputCapacityFrame (operand : String) :
    PreservesOutputCapacityFrame (unary "copy" operand "val") := by
  unfold unary
  apply cachedScalarOutput_preservesOutputCapacityFrame
  intro output
  apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
  all_goals
    simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
    rfl

theorem Internal.binaryAdd_preservesOutputCapacityFrame (left right : String) :
    PreservesOutputCapacityFrame (binary "add" left right) :=
  ordinaryBinary_preservesOutputCapacityFrame "add" left right ⟨by decide, by decide, by decide⟩

theorem nativeAdd_preservesOutputCapacityFrame (leftIsZero rightIsZero : Bool)
    (left right : String) :
    PreservesOutputCapacityFrame (nativeAdd leftIsZero rightIsZero left right) := by
  cases leftIsZero <;> cases rightIsZero <;>
    simp [nativeAdd, pure_preservesOutputCapacityFrame,
      binaryAdd_preservesOutputCapacityFrame]

theorem Internal.bytesIntoNativesInstruction_outputDefinitions
    (bytes : String) (outputs : List String) :
    Native.outputDefinitionsInInstruction
      (instruction "bytes_into_natives"
        [("bytes", toJson bytes), ("outputs", toJson outputs)]) = outputs.length := by
  have opcodeOk : Native.stringField
      (instruction "bytes_into_natives"
        [("bytes", toJson bytes), ("outputs", toJson outputs)]) "op" =
      .ok "bytes_into_natives" := by
    simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
      Lean.ToJson.toJson]
    rfl
  have outputsOk : Native.arrayField
      (instruction "bytes_into_natives"
        [("bytes", toJson bytes), ("outputs", toJson outputs)]) "outputs" =
      .ok ((outputs.map Json.str).toArray) := by
    simp [Native.arrayField, instruction, Json.getObjVal?, Json.mkObj, Json.getArr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
      Lean.ToJson.toJson, Lean.List.toJson, Lean.Array.toJson]
    rfl
  simp [Native.outputDefinitionsInInstruction, opcodeOk, outputsOk, Except.toOption]

theorem Internal.encodeInstruction_outputDefinitions (value : String) (outputs : List String) :
    Native.outputDefinitionsInInstruction
      (instruction "encode" [("input", toJson value), ("outputs", toJson outputs)]) =
      outputs.length := by
  have opcodeOk : Native.stringField
      (instruction "encode" [("input", toJson value), ("outputs", toJson outputs)]) "op" =
      .ok "encode" := by
    simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
      Lean.ToJson.toJson]
    rfl
  have outputsOk : Native.arrayField
      (instruction "encode" [("input", toJson value), ("outputs", toJson outputs)]) "outputs" =
      .ok ((outputs.map Json.str).toArray) := by
    simp [Native.arrayField, instruction, Json.getObjVal?, Json.mkObj, Json.getArr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
      Lean.ToJson.toJson, Lean.List.toJson, Lean.Array.toJson]
    rfl
  simp [Native.outputDefinitionsInInstruction, opcodeOk, outputsOk, Except.toOption]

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

private theorem freshEmit_bind_preservesOutputCapacityFrame
    (opcode : String) (fields : String → List (String × Json))
    (outputCount : ∀ output,
      Native.outputDefinitionsInInstruction (instruction opcode (fields output)) = 1)
    (next : String → LowerM α)
    (nextFrame : ∀ output, PreservesOutputCapacityFrame (next output)) :
    PreservesOutputCapacityFrame (do
      let output ← fresh
      emit opcode (fields output)
      next output) := by
  intro state
  let output := "%v" ++ state.next.repr
  let emitted := instruction opcode (fields output)
  let after : LowerState :=
    {state with next := state.next + 1, instructions := state.instructions.push emitted}
  have frame : OutputCapacityFrame state after := by
    apply OutputCapacityFrame.of_instruction_push emitted (by simp [after]) rfl
    change state.next + 1 - state.next ≤ Native.outputDefinitionsInInstruction emitted
    simp [emitted, outputCount]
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
  intro output
  apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
  all_goals
    simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
    rfl

private theorem lowerNativeToBool_preservesOutputCapacityFrame (value : String) :
    PreservesOutputCapacityFrame (lowerNativeToBool value) := by
  unfold lowerNativeToBool
  apply cachedOr_preservesOutputCapacityFrame
  apply bind_preservesOutputCapacityFrame _ _ (lowerTypedBoolConstant_preservesOutputCapacityFrame true)
  intro yes
  apply bind_preservesOutputCapacityFrame _ _ (lowerTypedBoolConstant_preservesOutputCapacityFrame false)
  intro no
  refine freshEmit_bind_preservesOutputCapacityFrame "cond_select"
    (fun output => [("bit", toJson value), ("a", toJson yes),
      ("b", toJson no), ("output", toJson output)]) ?_ _ ?_
  · intro output
    apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
    all_goals
      simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
        Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
      rfl
  · intro output state
    exact OutputCapacityFrame.of_sameInstructions rfl rfl

theorem Internal.lowerBoolGate_preservesOutputCapacityFrame (opcode left right : String)
    (ordinary : opcode ≠ "encode" ∧ opcode ≠ "bytes_into_natives" ∧
      opcode ≠ "into_coordinates") :
    PreservesOutputCapacityFrame (lowerBoolGate opcode left right) := by
  unfold lowerBoolGate
  apply bind_preservesOutputCapacityFrame _ _ (lowerNativeToBool_preservesOutputCapacityFrame left)
  intro leftBool
  apply bind_preservesOutputCapacityFrame _ _ (lowerNativeToBool_preservesOutputCapacityFrame right)
  intro rightBool
  apply cachedOr_preservesOutputCapacityFrame
  refine freshEmit_bind_preservesOutputCapacityFrame opcode
    (fun output => [("inputs", toJson [leftBool, rightBool]), ("output", toJson output)]) ?_ _ ?_
  · intro output
    apply instruction_scalarOutputDefinitions _ _ _ ordinary _
    all_goals
      simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
        Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
      rfl
  · intro result
    refine freshEmit_bind_preservesOutputCapacityFrame "encode"
      (fun output => [("input", toJson result), ("outputs", toJson [output])])
      (fun output => encodeInstruction_outputDefinitions result [output]) _ ?_
    intro output state
    exact OutputCapacityFrame.of_sameInstructions rfl rfl

theorem Internal.selectOperands_preservesOutputCapacityFrame (bit yes no : String) :
    PreservesOutputCapacityFrame (selectOperands bit yes no) := by
  by_cases equal : yes == no
  · simp [selectOperands, equal]
    exact pure_preservesOutputCapacityFrame yes
  · simp only [selectOperands, equal, Bool.false_eq_true, ↓reduceIte]
    apply cachedScalarOutput_preservesOutputCapacityFrame
    intro output
    apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
    all_goals
      simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
        Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
        Lean.ToJson.toJson]
      rfl

end Noctium.Backend.Zkir
