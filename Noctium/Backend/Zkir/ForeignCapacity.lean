import Noctium.Backend.Zkir.BytesCapacity

namespace Noctium.Backend.Zkir

open Lean
open Internal

theorem Internal.lowerForeignConstant_preservesOutputCapacityFrame
    (kind : Foreign.Kind) (encoding : Except String (List Nat)) :
    PreservesOutputCapacityFrame (lowerForeignConstant kind encoding) := by
  have cachedFrame (operands : List String) :=
    cachedScalarOutput_preservesOutputCapacityFrame
      ("load_constant:" ++ kind.nativeName, operands, none) "load_constant"
      (fun output => [("type", toJson kind.nativeName), ("encoding", toJson operands),
        ("output", toJson output)]) (by
        intro output
        apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
        all_goals
          simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
            Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
          rfl)
  cases encoding with
  | ok values =>
    have shown := cachedFrame (values.map fieldImmediate)
    simp [lowerForeignConstant] at shown ⊢
    exact shown
  | error message =>
    have frame := bind_preservesOutputCapacityFrame _ _
      (emit_preservesOutputCapacityFrame "noctium_invalid_lowering" [("message", toJson message)])
      (fun _ => cachedFrame [])
    have shown := frame
    simp [lowerForeignConstant, rejectLowering, pure_bind] at shown ⊢
    exact shown

private theorem assertEqual_preservesOutputCapacityFrame (left right : String) :
    PreservesOutputCapacityFrame (assertEqual left right) := by
  unfold assertEqual
  apply bind_preservesOutputCapacityFrame _ _
    (ordinaryBinary_preservesOutputCapacityFrame "test_eq" left right
      ⟨by decide, by decide, by decide⟩)
  intro equal
  exact emit_preservesOutputCapacityFrame "assert" [("cond", toJson equal)]

private theorem assertForeignNonzero_preservesOutputCapacityFrame
    (kind : Foreign.Kind) (value : String) :
    PreservesOutputCapacityFrame (assertForeignNonzero kind value) := by
  unfold assertForeignNonzero
  apply bind_preservesOutputCapacityFrame _ _ (lowerForeignConstant_preservesOutputCapacityFrame kind _)
  intro zero
  apply bind_preservesOutputCapacityFrame _ _
    (ordinaryBinary_preservesOutputCapacityFrame "test_eq" value zero
      ⟨by decide, by decide, by decide⟩)
  intro equal
  apply bind_preservesOutputCapacityFrame _ _
    (ordinaryUnary_preservesOutputCapacityFrame "not" equal
      ⟨by decide, by decide, by decide⟩)
  intro nonzero
  exact emit_preservesOutputCapacityFrame "assert" [("cond", toJson nonzero)]

theorem Internal.lowerForeignUnary_preservesOutputCapacityFrame
    (op : Foreign.UnaryOp) (value : String) :
    PreservesOutputCapacityFrame (lowerForeignUnary op value) := by
  cases op with
  | neg kind =>
    exact ordinaryUnary_preservesOutputCapacityFrame "neg" value ⟨by decide, by decide, by decide⟩
  | inv field =>
    unfold lowerForeignUnary
    apply bind_preservesOutputCapacityFrame _ _
      (assertForeignNonzero_preservesOutputCapacityFrame field.kind value)
    intro _
    exact ordinaryUnary_preservesOutputCapacityFrame "inv" value ⟨by decide, by decide, by decide⟩
  | mulGenerator curve =>
    unfold lowerForeignUnary
    apply cachedScalarOutput_preservesOutputCapacityFrame
    intro output
    apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
    all_goals
      simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
        Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
      rfl
  | x curve | y curve =>
    by_cases check : Native.coordinateExtractionRequiresNonidentity curve = true
    · simp only [lowerForeignUnary, check, ite_true]
      apply bind_preservesOutputCapacityFrame _ _
        (assertForeignNonzero_preservesOutputCapacityFrame (.point curve) value)
      intro _
      apply bind_preservesOutputCapacityFrame _ _ (lowerPointCoordinates_preservesOutputCapacityFrame value)
      intro _
      exact pure_preservesOutputCapacityFrame _
    · simp only [lowerForeignUnary, check]
      apply bind_preservesOutputCapacityFrame _ _ (lowerPointCoordinates_preservesOutputCapacityFrame value)
      intro _
      exact pure_preservesOutputCapacityFrame _

theorem Internal.lowerForeignBinary_preservesOutputCapacityFrame
    (op : Foreign.BinaryOp) (left right : String) :
    PreservesOutputCapacityFrame (lowerForeignBinary op left right) := by
  cases op with
  | add kind =>
    exact ordinaryBinary_preservesOutputCapacityFrame "add" left right ⟨by decide, by decide, by decide⟩
  | sub kind =>
    unfold lowerForeignBinary
    apply bind_preservesOutputCapacityFrame _ _
      (ordinaryUnary_preservesOutputCapacityFrame "neg" right ⟨by decide, by decide, by decide⟩)
    intro negated
    exact ordinaryBinary_preservesOutputCapacityFrame "add" left negated ⟨by decide, by decide, by decide⟩
  | mul kind =>
    exact ordinaryBinary_preservesOutputCapacityFrame "mul" left right ⟨by decide, by decide, by decide⟩
  | ecMul curve =>
    unfold lowerForeignBinary
    apply cachedScalarOutput_preservesOutputCapacityFrame
    intro output
    apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
    all_goals
      simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
        Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
      rfl
  | fromCoordinates curve =>
    unfold lowerForeignBinary
    refine cachedScalarOutput_match_bind_preservesOutputCapacityFrame
      ("from_coordinates:" ++ curve.name, [left, right], none) "from_coordinates"
      (fun output => [("inputs", toJson [left, right]), ("output", toJson output)]) ?_ _ ?_
    · intro output
      apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
      all_goals
        simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
          Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
        rfl
    · intro output
      apply bind_preservesOutputCapacityFrame _ _ (lowerPointCoordinates_preservesOutputCapacityFrame output)
      rintro ⟨x, y⟩
      apply bind_preservesOutputCapacityFrame _ _ (assertEqual_preservesOutputCapacityFrame left x)
      intro _
      apply bind_preservesOutputCapacityFrame _ _ (assertEqual_preservesOutputCapacityFrame right y)
      intro _
      exact pure_preservesOutputCapacityFrame output

theorem Internal.lowerForeignFromBytes_preservesOutputCapacityFrame
    (kind : Foreign.Kind) (length : Nat) (value : ByteOperands) :
    PreservesOutputCapacityFrame (lowerForeignFromBytes kind length value) := by
  let afterChunks : Foreign.Kind → List String → LowerM String := fun kind chunks => do
    if length == 0 then return ← lowerForeignConstant kind (Foreign.encodeField kind 0)
    let bytes ← lowerFixedBytesFromChunks length chunks
    let key : ExpressionKey := ("foreign_from_bytes:" ++ kind.nativeName, [bytes], some length)
    let output ← match (← get).expressions.lookup key with
      | some existing => pure existing
      | none => do
        let output ← fresh
        emit "from_bytes" [("bytes", toJson bytes), ("type", toJson kind.nativeName),
          ("output", toJson output)]
        modify fun state => {state with expressions := (key, output) :: state.expressions}
        pure output
    if let .point _ := kind then
      let roundtrip ← lowerForeignToBytes kind output
      for (original, encoded) in chunks.zip roundtrip.values do
        assertEqual original encoded
    pure output
  have afterChunksFrame : ∀ kind chunks, PreservesOutputCapacityFrame (afterChunks kind chunks) := by
    intro kind chunks
    cases kind with
    | base curve =>
      unfold afterChunks
      split
      · exact lowerForeignConstant_preservesOutputCapacityFrame (.base curve)
          (Foreign.encodeField (.base curve) 0)
      · apply bind_preservesOutputCapacityFrame _ _
          (lowerFixedBytesFromChunks_preservesOutputCapacityFrame length chunks)
        intro bytes
        let key : ExpressionKey := ("foreign_from_bytes:" ++ (Foreign.Kind.base curve).nativeName,
          [bytes], some length)
        apply cachedScalarOutput_match_bind_preservesOutputCapacityFrame key "from_bytes"
          (fun output => [("bytes", toJson bytes),
            ("type", toJson (Foreign.Kind.base curve).nativeName), ("output", toJson output)])
        · intro output
          exact instruction_scalarOutputDefinitions "from_bytes"
            [("bytes", toJson bytes), ("type", toJson (Foreign.Kind.base curve).nativeName),
              ("output", toJson output)]
            (by rfl) ⟨by decide, by decide, by decide⟩ (by
              simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
                Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
                Lean.ToJson.toJson]
              rfl)
        · intro output
          exact pure_preservesOutputCapacityFrame output
    | scalar curve =>
      unfold afterChunks
      split
      · exact lowerForeignConstant_preservesOutputCapacityFrame (.scalar curve)
          (Foreign.encodeField (.scalar curve) 0)
      · apply bind_preservesOutputCapacityFrame _ _
          (lowerFixedBytesFromChunks_preservesOutputCapacityFrame length chunks)
        intro bytes
        let key : ExpressionKey := ("foreign_from_bytes:" ++ (Foreign.Kind.scalar curve).nativeName,
          [bytes], some length)
        apply cachedScalarOutput_match_bind_preservesOutputCapacityFrame key "from_bytes"
          (fun output => [("bytes", toJson bytes),
            ("type", toJson (Foreign.Kind.scalar curve).nativeName), ("output", toJson output)])
        · intro output
          exact instruction_scalarOutputDefinitions "from_bytes"
            [("bytes", toJson bytes), ("type", toJson (Foreign.Kind.scalar curve).nativeName),
              ("output", toJson output)]
            (by rfl) ⟨by decide, by decide, by decide⟩ (by
              simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
                Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
                Lean.ToJson.toJson]
              rfl)
        · intro output
          exact pure_preservesOutputCapacityFrame output
    | point curve =>
      unfold afterChunks
      split
      · exact lowerForeignConstant_preservesOutputCapacityFrame (.point curve)
          (Foreign.encodeField (.point curve) 0)
      · apply bind_preservesOutputCapacityFrame _ _
          (lowerFixedBytesFromChunks_preservesOutputCapacityFrame length chunks)
        intro bytes
        let key : ExpressionKey := ("foreign_from_bytes:" ++ (Foreign.Kind.point curve).nativeName,
          [bytes], some length)
        apply cachedScalarOutput_match_bind_preservesOutputCapacityFrame key "from_bytes"
          (fun output => [("bytes", toJson bytes),
            ("type", toJson (Foreign.Kind.point curve).nativeName), ("output", toJson output)])
        · intro output
          exact instruction_scalarOutputDefinitions "from_bytes"
            [("bytes", toJson bytes), ("type", toJson (Foreign.Kind.point curve).nativeName),
              ("output", toJson output)]
            (by rfl) ⟨by decide, by decide, by decide⟩ (by
              simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
                Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
                Lean.ToJson.toJson]
              rfl)
        · intro output
          apply bind_preservesOutputCapacityFrame _ _
            (lowerForeignToBytes_preservesOutputCapacityFrame (.point curve) output)
          intro roundtrip
          apply forIn_preservesOutputCapacityFrame_of_mem
            (chunks.zip roundtrip.values) ()
          intro pair member accumulator
          rcases pair with ⟨original, encoded⟩
          apply bind_preservesOutputCapacityFrame _ _
            (assertEqual_preservesOutputCapacityFrame original encoded)
          intro _
          exact pure_preservesOutputCapacityFrame (ForInStep.yield accumulator)
  let rest : Foreign.Kind → LowerM String := fun kind => do
    let chunks ← byteChunks length value
    afterChunks kind chunks
  have restFrame : ∀ kind, PreservesOutputCapacityFrame (rest kind) := by
    intro kind
    unfold rest
    apply bind_preservesOutputCapacityFrame _ _
      (byteChunks_preservesOutputCapacityFrame length value)
    intro chunks
    exact afterChunksFrame kind chunks
  cases kind with
  | base curve =>
    have shown := restFrame (.base curve)
    simp [lowerForeignFromBytes, rest, afterChunks] at shown ⊢
    exact shown
  | scalar curve =>
    have shown := restFrame (.scalar curve)
    simp [lowerForeignFromBytes, rest, afterChunks] at shown ⊢
    exact shown
  | point curve =>
    by_cases exactLength : length == (Foreign.Kind.point curve).byteLength
    · have shown := restFrame (.point curve)
      simp [lowerForeignFromBytes, exactLength, rest, afterChunks] at shown ⊢
      exact shown
    · have rejected : PreservesOutputCapacityFrame (do
          rejectLowering "foreign point decoding requires the curve's exact byte length"
          let chunks ← byteChunks length value
          afterChunks (.point curve) chunks) := by
        unfold rejectLowering
        apply bind_preservesOutputCapacityFrame _ _ (emit_preservesOutputCapacityFrame _ _)
        intro _
        exact restFrame (.point curve)
      have shown := rejected
      simp [lowerForeignFromBytes, exactLength, afterChunks] at shown ⊢
      exact shown

theorem Internal.lowerToBytes32Bytes_preservesOutputCapacityFrame (value : String) :
    PreservesOutputCapacityFrame (lowerToBytes32Bytes value) := by
  unfold lowerToBytes32Bytes
  refine cachedScalarOutput_match_preservesOutputCapacityFrame ("to_bytes", [value], none) "to_bytes"
    (fun output => [("input", toJson value), ("output", toJson output)]) ?_
  intro output
  apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
  all_goals
    simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
    rfl

theorem Internal.lowerToBytes32_preservesOutputCapacityFrame (value : String) :
    PreservesOutputCapacityFrame (lowerToBytes32 value) := by
  unfold lowerToBytes32
  exact bind_preservesOutputCapacityFrame _ _ (lowerToBytes32Bytes_preservesOutputCapacityFrame value)
    encodeBytes32_preservesOutputCapacityFrame

private theorem bytes32Chunks_preservesOutputCapacityFrame (values : List String) :
    PreservesOutputCapacityFrame (bytes32Chunks values) := by
  unfold bytes32Chunks
  split
  · exact pure_preservesOutputCapacityFrame _
  · apply bind_preservesOutputCapacityFrame _ _ (packBytes_preservesOutputCapacityFrame _)
    intro _
    exact pure_preservesOutputCapacityFrame _
  · exact rejectThenPure_preservesOutputCapacityFrame _ _

private theorem lowerBytesFromChunks_preservesOutputCapacityFrame (low31 highByte : String) :
    PreservesOutputCapacityFrame (lowerBytesFromChunks low31 highByte) := by
  exact lowerFixedBytesFromChunks_preservesOutputCapacityFrame 32 [low31, highByte]

private theorem fromBytes_outputDefinitions (typeName bytes output : String) :
    Native.outputDefinitionsInInstruction (instruction "from_bytes"
      [("bytes", toJson bytes), ("type", toJson typeName), ("output", toJson output)]) = 1 := by
  apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
  all_goals
    simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
    rfl

theorem Internal.lowerFromBytes32_preservesOutputCapacityFrame (target : Ty) (values : List String) :
    PreservesOutputCapacityFrame (lowerFromBytes32 target values) := by
  unfold lowerFromBytes32
  apply bind_preservesOutputCapacityFrame _ _ (bytes32Chunks_preservesOutputCapacityFrame values)
  rintro ⟨low31, highByte⟩
  apply bind_preservesOutputCapacityFrame _ _
    (lowerBytesFromChunks_preservesOutputCapacityFrame low31 highByte)
  intro bytes
  let typeName := nativeTypeName target
  refine cachedScalarOutput_match_bind_preservesOutputCapacityFrame
    ("from_bytes:" ++ typeName, [bytes], none) "from_bytes"
    (fun output => [("bytes", toJson bytes), ("type", toJson typeName),
      ("output", toJson output)]) (fromBytes_outputDefinitions typeName bytes) _ ?_
  intro output
  split
  · apply bind_preservesOutputCapacityFrame _ _ (lowerToBytes32_preservesOutputCapacityFrame output)
    rintro ⟨roundtripLow, roundtripHigh⟩
    apply bind_preservesOutputCapacityFrame _ _
      (ordinaryBinary_preservesOutputCapacityFrame "test_eq" highByte roundtripHigh
        ⟨by decide, by decide, by decide⟩)
    intro highEq
    apply bind_preservesOutputCapacityFrame _ _ (emit_preservesOutputCapacityFrame "assert" _)
    intro _
    apply bind_preservesOutputCapacityFrame _ _
      (ordinaryBinary_preservesOutputCapacityFrame "test_eq" low31 roundtripLow
        ⟨by decide, by decide, by decide⟩)
    intro lowEq
    apply bind_preservesOutputCapacityFrame _ _ (emit_preservesOutputCapacityFrame "assert" _)
    intro _
    exact pure_preservesOutputCapacityFrame output
  · exact pure_preservesOutputCapacityFrame output

theorem Internal.lowerFromBytes_preservesOutputCapacityFrame
    (target : Ty) (length : Nat) (value : ByteOperands) :
    PreservesOutputCapacityFrame (lowerFromBytes target length value) := by
  have parsedFrame (bytes typeName : String) :=
    cachedScalarOutput_match_preservesOutputCapacityFrame
      ("from_bytes:" ++ typeName, [bytes], none) "from_bytes"
      (fun output => [("bytes", toJson bytes), ("type", toJson typeName),
        ("output", toJson output)]) (fromBytes_outputDefinitions typeName bytes)
  unfold lowerFromBytes
  apply bind_preservesOutputCapacityFrame _ _ (byteChunks_preservesOutputCapacityFrame length value)
  intro chunks
  split
  · split
    · exact pure_preservesOutputCapacityFrame _
    · exact lowerJubjubScalarFromNative_preservesOutputCapacityFrame _
    · exact rejectThenPure_preservesOutputCapacityFrame _ _
  · split
    all_goals try exact rejectThenPure_preservesOutputCapacityFrame _ _
    all_goals
      apply bind_preservesOutputCapacityFrame _ _
        (lowerFixedBytesFromChunks_preservesOutputCapacityFrame length chunks)
      intro bytes
      first
      | exact parsedFrame bytes (nativeTypeName .native)
      | exact parsedFrame bytes (nativeTypeName .jubjubScalar)

end Noctium.Backend.Zkir
