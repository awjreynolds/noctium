import Noctium.Backend.Zkir.ScalarCapacity

namespace Noctium.Backend.Zkir

open Lean
open Internal

private theorem encodeFreshOutputs_preservesOutputCapacityFrame
    (op inputField : String) (value : Json) (keys : List ExpressionKey)
    (outputCount : ∀ outputs : List String,
      Native.outputDefinitionsInInstruction
        (instruction op [(inputField, value), ("outputs", toJson outputs)]) =
        outputs.length) :
    PreservesOutputCapacityFrame (encodeFreshOutputs op inputField value keys) := by
  intro state
  unfold encodeFreshOutputs
  simp only [StateT.run_bind]
  cases allocatedResult :
      ((keys.mapM (fun _ => fresh) : LowerM (List String)).run state) with
  | mk outputs allocated =>
    have allocatedState : allocated = {state with next := state.next + keys.length} := by
      simpa [allocatedResult] using freshList_state keys state
    have outputLength : outputs.length = keys.length := by
      simpa [allocatedResult] using freshList_length keys state
    rw [allocatedState]
    let emitted := instruction op [(inputField, value), ("outputs", toJson outputs)]
    change OutputCapacityFrame state {state with
      next := state.next + keys.length
      instructions := state.instructions.push emitted
      expressions := keys.zip outputs ++ state.expressions}
    apply OutputCapacityFrame.of_instruction_push emitted
    · simp
    · rfl
    · change state.next + keys.length - state.next ≤
        Native.outputDefinitionsInInstruction emitted
      rw [show Native.outputDefinitionsInInstruction emitted = outputs.length from outputCount _,
        outputLength]
      omega

theorem Internal.encodeCachedOutputs_preservesOutputCapacityFrame
    (op inputField : String) (value : Json) (keys : List ExpressionKey)
    (outputCount : ∀ outputs : List String,
      Native.outputDefinitionsInInstruction
        (instruction op [(inputField, value), ("outputs", toJson outputs)]) =
        outputs.length) :
    PreservesOutputCapacityFrame (encodeCachedOutputs op inputField value keys) := by
  intro state
  let cached := keys.map (fun key => state.expressions.lookup key)
  change OutputCapacityFrame state
    ((if cached.all Option.isSome then
        (pure (cached.filterMap id) : LowerM (List String))
      else encodeFreshOutputs op inputField value keys).run state).2
  cases cached.all Option.isSome
  · exact encodeFreshOutputs_preservesOutputCapacityFrame op inputField value keys outputCount state
  · exact OutputCapacityFrame.refl state

theorem Internal.encodeForeign_preservesOutputCapacityFrame (kind : Foreign.Kind) (value : String) :
    PreservesOutputCapacityFrame (encodeForeign kind value) := by
  unfold encodeForeign
  apply encodeCachedOutputs_preservesOutputCapacityFrame
  exact encodeInstruction_outputDefinitions value

private theorem intoCoordinatesInstruction_outputDefinitions
    (point x y : String) :
    Native.outputDefinitionsInInstruction
      (instruction "into_coordinates" [("point", toJson point),
        ("outputs", toJson [x, y])]) = 2 := by
  have opcodeOk : Native.stringField
      (instruction "into_coordinates" [("point", toJson point),
        ("outputs", toJson [x, y])]) "op" = .ok "into_coordinates" := by
    simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
      Lean.ToJson.toJson]
    rfl
  have outputsOk : Native.arrayField
      (instruction "into_coordinates" [("point", toJson point),
        ("outputs", toJson [x, y])]) "outputs" =
      .ok #[Json.str x, Json.str y] := by
    simp [Native.arrayField, instruction, Json.getObjVal?, Json.mkObj, Json.getArr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
      Lean.ToJson.toJson, Lean.List.toJson, Lean.Array.toJson]
    rfl
  simp [Native.outputDefinitionsInInstruction, opcodeOk, outputsOk, Except.toOption]

theorem Internal.lowerJubjubScalarFromNative_preservesOutputCapacityFrame (native : String) :
    PreservesOutputCapacityFrame (lowerJubjubScalarFromNative native) := by
  intro state
  cases hit : state.expressions.lookup ("jubjub_scalar_from_native", [native], none) with
  | some output =>
    simp [lowerJubjubScalarFromNative, hit]
    exact OutputCapacityFrame.refl _
  | none =>
    simp [lowerJubjubScalarFromNative, hit, fresh, emit,
      StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_set]
    change OutputCapacityFrame state
      {state with
        next := state.next + 1
        instructions := state.instructions.push (instruction "jubjub_scalar_from_native"
          [("native", toJson native),
            ("output", toJson ("%v" ++ state.next.repr))])
        expressions := (("jubjub_scalar_from_native", [native], none),
          "%v" ++ state.next.repr) :: state.expressions}
    let fields := [("native", toJson native),
      ("output", toJson ("%v" ++ state.next.repr))]
    have opcodeOk : Native.stringField
        (instruction "jubjub_scalar_from_native" fields) "op" =
          .ok "jubjub_scalar_from_native" := by
      simp [fields, Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
        Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
        Lean.ToJson.toJson]
      rfl
    have outputOk : (Native.stringField (instruction "jubjub_scalar_from_native" fields)
        "output").isOk = true := by
      simp [fields, Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
        Std.TreeMap.Raw.get?_eq_getElem?, Lean.ToJson.toJson]
      rfl
    have outputCount := instruction_scalarOutputDefinitions "jubjub_scalar_from_native"
      fields opcodeOk ⟨by decide, by decide, by decide⟩ outputOk
    refine OutputCapacityFrame.of_instruction_push _ (by simp) rfl ?_
    rw [outputCount]
    simp

theorem Internal.lowerJubjubScalarToNative_preservesOutputCapacityFrame (scalar : String) :
    PreservesOutputCapacityFrame (lowerJubjubScalarToNative scalar) := by
  intro state
  cases hit : state.expressions.lookup ("encode_jubjub_scalar", [scalar], none) with
  | some output =>
    simp [lowerJubjubScalarToNative, hit]
    exact OutputCapacityFrame.refl _
  | none =>
    simp [lowerJubjubScalarToNative, hit, fresh, emit,
      StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_set,
      toJson, List.toJson, Array.toJson]
    change OutputCapacityFrame state
      {state with
        next := state.next + 1
        instructions := state.instructions.push (instruction "encode"
          [("input", Json.str scalar),
            ("outputs", Json.arr #[Json.str ("%v" ++ state.next.repr)])])
        expressions := (("encode_jubjub_scalar", [scalar], none),
          "%v" ++ state.next.repr) :: state.expressions}
    have outputCount := encodeInstruction_outputDefinitions scalar
      ["%v" ++ state.next.repr]
    refine OutputCapacityFrame.of_instruction_push _ (by simp) rfl ?_
    have emittedCount : Native.outputDefinitionsInInstruction
        (instruction "encode"
          [("input", Json.str scalar),
            ("outputs", Json.arr #[Json.str ("%v" ++ state.next.repr)])]) = 1 := by
      simpa [toJson, List.toJson, Array.toJson] using outputCount
    rw [emittedCount]
    simp

theorem Internal.lowerPointCoordinates_preservesOutputCapacityFrame (point : String) :
    PreservesOutputCapacityFrame (lowerPointCoordinates point) := by
  intro state
  cases hit : state.pointCoordinates.lookup point with
  | some outputs =>
    simp [lowerPointCoordinates, hit]
    exact OutputCapacityFrame.refl _
  | none =>
    simp [lowerPointCoordinates, hit, fresh, emit,
      StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_set,
      toJson, List.toJson, Array.toJson]
    change OutputCapacityFrame state
      {state with
        next := state.next + 1 + 1
        instructions := state.instructions.push (instruction "into_coordinates"
          [("point", Json.str point),
            ("outputs", Json.arr #[Json.str ("%v" ++ state.next.repr),
              Json.str ("%v" ++ (state.next + 1).repr)])])
        pointCoordinates := (point,
          ("%v" ++ state.next.repr, "%v" ++ (state.next + 1).repr)) ::
          state.pointCoordinates}
    have outputCount := intoCoordinatesInstruction_outputDefinitions point
      ("%v" ++ state.next.repr) ("%v" ++ (state.next + 1).repr)
    refine OutputCapacityFrame.of_instruction_push _ ?_ rfl ?_
    · change state.next ≤ state.next + 2
      omega
    have emittedCount : Native.outputDefinitionsInInstruction
        (instruction "into_coordinates"
          [("point", Json.str point),
            ("outputs", Json.arr #[Json.str ("%v" ++ state.next.repr),
              Json.str ("%v" ++ (state.next + 1).repr)])]) = 2 := by
      simpa [toJson, List.toJson, Array.toJson] using outputCount
    change state.next + 1 + 1 - state.next ≤ _
    rw [emittedCount]
    omega

private theorem lowerPointFromCoordinatesFresh_preservesOutputCapacityFrame (x y : String) :
    PreservesOutputCapacityFrame (lowerPointFromCoordinatesFresh x y) := by
  intro state
  simp [lowerPointFromCoordinatesFresh, fresh, emit,
    StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_set,
    toJson, List.toJson, Array.toJson]
  change OutputCapacityFrame state
    {state with
      next := state.next + 1
      instructions := state.instructions.push (instruction "from_coordinates"
        [("inputs", Json.arr #[Json.str x, Json.str y]),
          ("output", Json.str ("%v" ++ state.next.repr))])}
  let fields := [("inputs", toJson [x, y]),
    ("output", toJson ("%v" ++ state.next.repr))]
  have opcodeOk : Native.stringField (instruction "from_coordinates" fields) "op" =
      .ok "from_coordinates" := by
    simp [fields, Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
      Lean.ToJson.toJson]
    rfl
  have outputOk : (Native.stringField (instruction "from_coordinates" fields)
      "output").isOk = true := by
    simp [fields, Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Lean.ToJson.toJson, List.toJson, Array.toJson]
    rfl
  have outputCount := instruction_scalarOutputDefinitions "from_coordinates" fields
    opcodeOk ⟨by decide, by decide, by decide⟩ outputOk
  have emittedCount : Native.outputDefinitionsInInstruction
      (instruction "from_coordinates"
        [("inputs", Json.arr #[Json.str x, Json.str y]),
          ("output", Json.str ("%v" ++ state.next.repr))]) = 1 := by
    simpa [fields, toJson, List.toJson, Array.toJson] using outputCount
  refine OutputCapacityFrame.of_instruction_push _ (by simp) rfl ?_
  rw [emittedCount]
  simp

private theorem lowerPointFromCoordinatesFinish_preservesOutputCapacityFrame
    (key : ExpressionKey) (x y point : String) :
    PreservesOutputCapacityFrame (lowerPointFromCoordinatesFinish key x y point) := by
  unfold lowerPointFromCoordinatesFinish
  apply bind_preservesOutputCapacityFrame _ _ (lowerPointCoordinates_preservesOutputCapacityFrame point)
  intro coordinates
  apply bind_preservesOutputCapacityFrame _ _ (emit_preservesOutputCapacityFrame _ _)
  intro ignored
  apply bind_preservesOutputCapacityFrame _ _ (emit_preservesOutputCapacityFrame _ _)
  intro ignored
  apply bind_preservesOutputCapacityFrame _ _
    (modify_preservesOutputCapacityFrame (fun state =>
      {state with expressions := (key, point) :: state.expressions})
      (fun _ => rfl) (fun _ => rfl))
  intro ignored
  exact pure_preservesOutputCapacityFrame _

theorem Internal.lowerPointFromCoordinates_preservesOutputCapacityFrame (x y : String) :
    PreservesOutputCapacityFrame (lowerPointFromCoordinates x y) := by
  intro state
  cases hit : state.expressions.lookup ("from_coordinates_jubjub", [x, y], none) with
  | some point =>
    simp [lowerPointFromCoordinates, hit]
    exact OutputCapacityFrame.refl _
  | none =>
    have result := bind_preservesOutputCapacityFrame
      (lowerPointFromCoordinatesFresh x y)
      (fun point => lowerPointFromCoordinatesFinish
        ("from_coordinates_jubjub", [x, y], none) x y point)
      (lowerPointFromCoordinatesFresh_preservesOutputCapacityFrame x y)
      (fun point => lowerPointFromCoordinatesFinish_preservesOutputCapacityFrame
        ("from_coordinates_jubjub", [x, y], none) x y point)
    simpa [lowerPointFromCoordinates, hit, StateT.run_bind, StateT.run_get] using
      result state

theorem Internal.freshLessThan_preservesOutputCapacityFrame (a b : String) (bits : Nat) :
    PreservesOutputCapacityFrame (do
      let output ← fresh
      emit "less_than" [("a", toJson a), ("b", toJson b), ("bits", toJson bits),
        ("output", toJson output)]
      pure output) := by
  intro state
  simp [fresh, emit, StateT.run_bind, StateT.run_get, StateT.run_modify,
    StateT.run_set, instruction, toJson]
  let output := "%v" ++ state.next.repr
  let fields := [("a", toJson a), ("b", toJson b), ("bits", toJson bits),
    ("output", toJson output)]
  let emitted := instruction "less_than"
    [("a", toJson a), ("b", toJson b), ("bits", toJson bits), ("output", toJson output)]
  change OutputCapacityFrame state
    {state with next := state.next + 1, instructions := state.instructions.push emitted}
  have opcodeOk : Native.stringField (instruction "less_than" fields) "op" =
      .ok "less_than" := by
    simp [fields, Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
      Lean.ToJson.toJson]
    rfl
  have outputOk :
      (Native.stringField (instruction "less_than" fields) "output").isOk = true := by
    simp [fields, Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Lean.ToJson.toJson]
    rfl
  have outputCount := instruction_scalarOutputDefinitions "less_than" fields opcodeOk
    ⟨by decide, by decide, by decide⟩ outputOk
  have emittedCount : Native.outputDefinitionsInInstruction emitted = 1 := by
    simpa [emitted, fields, output, toJson, List.toJson, Array.toJson] using outputCount
  apply OutputCapacityFrame.of_instruction_push emitted
  · change state.next ≤ state.next + 1
    omega
  · rfl
  · rw [emittedCount]
    change state.next + 1 - state.next ≤ 1
    omega

theorem constrainUnsigned_preservesOutputCapacityFrame (maximum : Nat)
    (value : String) : PreservesOutputCapacityFrame (constrainUnsigned maximum value) := by
  intro state
  by_cases isZero : maximum = 0
  · simpa [constrainUnsigned, isZero] using
      (emit_preservesOutputCapacityFrame "constrain_eq"
        [("a", toJson value), ("b", toJson ("0x00" : String))] state)
  · by_cases exactPower : maximum + 1 = 2 ^ (maximum.log2 + 1)
    · simpa [constrainUnsigned, isZero, exactPower] using
        (emit_preservesOutputCapacityFrame "constrain_bits"
          [("val", toJson value), ("bits", toJson (maximum.log2 + 1))] state)
    · have suffixFrame : PreservesOutputCapacityFrame (do
          let output ← fresh
          emit "less_than" [("a", toJson value),
            ("b", toJson (fieldImmediate (maximum + 1))),
            ("bits", toJson (maximum.log2 + 1)), ("output", toJson output)]
          emit "assert" [("cond", toJson output)]) := by
        have combined := bind_preservesOutputCapacityFrame _ _
          (freshLessThan_preservesOutputCapacityFrame value
            (fieldImmediate (maximum + 1)) (maximum.log2 + 1))
          (fun output => emit_preservesOutputCapacityFrame "assert" [("cond", toJson output)])
        simpa [StateT.run_bind, StateT.run_pure] using combined
      have bodyFrame : PreservesOutputCapacityFrame (do
          emit "constrain_bits" [("val", toJson value), ("bits", toJson (maximum.log2 + 1))]
          let output ← fresh
          emit "less_than" [("a", toJson value),
            ("b", toJson (fieldImmediate (maximum + 1))),
            ("bits", toJson (maximum.log2 + 1)), ("output", toJson output)]
          emit "assert" [("cond", toJson output)]) := by
        apply bind_preservesOutputCapacityFrame _ _
          (emit_preservesOutputCapacityFrame "constrain_bits"
            [("val", toJson value), ("bits", toJson (maximum.log2 + 1))])
        intro _
        exact suffixFrame
      simpa [constrainUnsigned, isZero, exactPower] using bodyFrame state

theorem nativeUIntAdd_preservesOutputCapacityFrame (maximum : Nat)
    (leftIsZero rightIsZero : Bool) (left right : String) :
    PreservesOutputCapacityFrame (nativeUIntAdd maximum leftIsZero rightIsZero left right) := by
  apply bind_preservesOutputCapacityFrame _ _
    (nativeAdd_preservesOutputCapacityFrame leftIsZero rightIsZero left right)
  intro output
  apply bind_preservesOutputCapacityFrame _ _
    (constrainUnsigned_preservesOutputCapacityFrame maximum output)
  intro _
  exact pure_preservesOutputCapacityFrame output

theorem constrainType_preservesOutputCapacityFrame (ty : Ty) (value : String) :
    PreservesOutputCapacityFrame (constrainType ty value) := by
  cases ty with
  | native => exact pure_preservesOutputCapacityFrame ()
  | bool => exact emit_preservesOutputCapacityFrame "constrain_to_boolean" [("val", toJson value)]
  | uint maximum => exact constrainUnsigned_preservesOutputCapacityFrame maximum value
  | bytes _ =>
    simpa [constrainType, rejectLowering] using
      emit_preservesOutputCapacityFrame "noctium_invalid_lowering"
        [("message", toJson "Bytes32 must be expanded into byte inputs")]
  | opaqueBytes => exact pure_preservesOutputCapacityFrame ()
  | opaqueString => exact pure_preservesOutputCapacityFrame ()
  | jubjubScalar =>
    simpa [constrainType, rejectLowering] using
      emit_preservesOutputCapacityFrame "noctium_invalid_lowering"
        [("message", toJson "opaque values require their typed input bridge")]
  | jubjubPoint =>
    simpa [constrainType, rejectLowering] using
      emit_preservesOutputCapacityFrame "noctium_invalid_lowering"
        [("message", toJson "opaque values require their typed input bridge")]
  | foreign _ =>
    simpa [constrainType, rejectLowering] using
      emit_preservesOutputCapacityFrame "noctium_invalid_lowering"
        [("message", toJson "opaque values require their typed input bridge")]

theorem Internal.lowerInputRead_preservesOutputCapacityFrame (op : String) (raw : Bool)
    (identifier : String) (ty : Json := nativeType) :
    PreservesOutputCapacityFrame (lowerInputRead op raw identifier ty) := by
  cases raw
  · simpa [lowerInputRead] using emit_preservesOutputCapacityFrame op
      [("guard", Json.null), ("type", ty), ("output", toJson identifier)]
  · simp [lowerInputRead]
    exact pure_preservesOutputCapacityFrame ()

private theorem lowerInputRequirement_preservesOutputCapacityFrame (op : String)
    (raw : Bool) (spec : Native.InputRequirement) :
    PreservesOutputCapacityFrame (lowerInputRequirement op raw spec) := by
  unfold lowerInputRequirement
  apply bind_preservesOutputCapacityFrame _ _
    (lowerInputRead_preservesOutputCapacityFrame op raw spec.identifier)
  intro _
  exact constrainType_preservesOutputCapacityFrame spec.ty spec.identifier

theorem Internal.lowerInputRequirements_preservesOutputCapacityFrame (op : String)
    (raw : Bool) (requirements : List Native.InputRequirement) :
    PreservesOutputCapacityFrame (lowerInputRequirements op raw requirements) := by
  induction requirements with
  | nil => exact pure_preservesOutputCapacityFrame ()
  | cons spec rest ih =>
    apply bind_preservesOutputCapacityFrame _ _
      (lowerInputRequirement_preservesOutputCapacityFrame op raw spec)
    intro _
    exact ih

end Noctium.Backend.Zkir
