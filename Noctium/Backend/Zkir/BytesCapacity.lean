import Noctium.Backend.Zkir.Bytes

namespace Noctium.Backend.Zkir

open Lean
open Internal

theorem Internal.lowerFixedBytesFromChunks_preservesOutputCapacityFrame
    (length : Nat) (chunks : List String) :
    PreservesOutputCapacityFrame (lowerFixedBytesFromChunks length chunks) := by
  unfold lowerFixedBytesFromChunks
  split
  · exact rejectThenPure_preservesOutputCapacityFrame _ _
  · apply cachedScalarOutput_preservesOutputCapacityFrame
    intro output
    exact instruction_scalarOutputDefinitions "bytes_from_natives"
      [("inputs", toJson chunks), ("len", toJson length), ("output", toJson output)]
      (by rfl) ⟨by decide, by decide, by decide⟩ (by
        simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
          Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
        rfl)

private theorem encodeByte_preservesOutputCapacityFrame (byte : String) :
    PreservesOutputCapacityFrame (encodeByte byte) := by
  unfold encodeByte
  refine cachedScalarOutput_preservesOutputCapacityFrame
    ("encode_byte", [byte], none) "encode"
    (fun output => [("input", toJson byte), ("outputs", toJson [output])]) ?_
  intro output
  exact encodeInstruction_outputDefinitions byte [output]

theorem Internal.lowerFixedReverse_preservesOutputCapacityFrame (length : Nat)
    (value : ByteOperands) :
    PreservesOutputCapacityFrame (lowerFixedReverse length value) := by
  intro state
  unfold lowerFixedReverse
  split
  · exact pure_preservesOutputCapacityFrame _ state
  · apply bind_preservesOutputCapacityFrame _ _ (byteChunks_preservesOutputCapacityFrame length value)
    intro chunks
    apply bind_preservesOutputCapacityFrame _ _
      (lowerFixedBytesFromChunks_preservesOutputCapacityFrame length chunks)
    intro input
    let key : ExpressionKey := ("reverse", [input], none)
    exact cachedScalarOutput_match_bind_preservesOutputCapacityFrame key "reverse"
      (fun output => [("bytes", toJson input), ("output", toJson output)])
      (by
        intro output
        exact instruction_scalarOutputDefinitions "reverse"
          [("bytes", toJson input), ("output", toJson output)] (by rfl)
          ⟨by decide, by decide, by decide⟩ (by
            simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
              Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
              Lean.ToJson.toJson]
            rfl))
      (fun output => encodeFixedBytes length output)
      (by intro output; exact encodeFixedBytes_preservesOutputCapacityFrame length output)

theorem Internal.lowerFixedSlice_preservesOutputCapacityFrame
    (length start end_ : Nat) (value : ByteOperands) :
    PreservesOutputCapacityFrame (lowerFixedSlice length start end_ value) := by
  intro state
  unfold lowerFixedSlice
  split
  · exact rejectThenPure_preservesOutputCapacityFrame _ _ state
  · split
    · exact pure_preservesOutputCapacityFrame _ state
    · split
      · split
        · exact rejectThenPure_preservesOutputCapacityFrame _ _ state
        · exact pure_preservesOutputCapacityFrame _ state
      · apply bind_preservesOutputCapacityFrame _ _ (byteChunks_preservesOutputCapacityFrame length value)
        intro chunks
        apply bind_preservesOutputCapacityFrame _ _
          (lowerFixedBytesFromChunks_preservesOutputCapacityFrame length chunks)
        intro input
        let key : ExpressionKey := ("slice:" ++ toString start, [input], some (end_ - start))
        exact cachedScalarOutput_match_bind_preservesOutputCapacityFrame key "slice"
          (fun output => [("bytes", toJson input), ("start", toJson start),
            ("len", toJson (end_ - start)), ("output", toJson output)])
          (by
            intro output
            exact instruction_scalarOutputDefinitions "slice"
              [("bytes", toJson input), ("start", toJson start),
                ("len", toJson (end_ - start)), ("output", toJson output)] (by rfl)
              ⟨by decide, by decide, by decide⟩ (by
                simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
                  Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
                  Lean.ToJson.toJson]
                rfl))
          (fun output => encodeFixedBytes (end_ - start) output)
          (by intro output; exact encodeFixedBytes_preservesOutputCapacityFrame (end_ - start) output)

theorem Internal.lowerFixedConcat_preservesOutputCapacityFrame
    (leftLength rightLength : Nat) (left right : ByteOperands) :
    PreservesOutputCapacityFrame (lowerFixedConcat leftLength rightLength left right) := by
  unfold lowerFixedConcat
  split
  · exact pure_preservesOutputCapacityFrame _
  split
  · exact pure_preservesOutputCapacityFrame _
  split
  · split
    · exact rejectThenPure_preservesOutputCapacityFrame _ _
    · exact pure_preservesOutputCapacityFrame _
  split
  · apply bind_preservesOutputCapacityFrame _ _
      (byteChunks_preservesOutputCapacityFrame leftLength left)
    intro leftChunks
    apply bind_preservesOutputCapacityFrame _ _
      (byteChunks_preservesOutputCapacityFrame rightLength right)
    intro rightChunks
    exact pure_preservesOutputCapacityFrame _
  · apply bind_preservesOutputCapacityFrame _ _
      (byteChunks_preservesOutputCapacityFrame leftLength left)
    intro leftChunks
    apply bind_preservesOutputCapacityFrame _ _
      (lowerFixedBytesFromChunks_preservesOutputCapacityFrame leftLength leftChunks)
    intro leftBytes
    apply bind_preservesOutputCapacityFrame _ _
      (byteChunks_preservesOutputCapacityFrame rightLength right)
    intro rightChunks
    apply bind_preservesOutputCapacityFrame _ _
      (lowerFixedBytesFromChunks_preservesOutputCapacityFrame rightLength rightChunks)
    intro rightBytes
    apply cachedScalarOutput_match_bind_preservesOutputCapacityFrame
      ("concat", [leftBytes, rightBytes], none) "concat"
      (fun output => [("inputs", toJson [leftBytes, rightBytes]), ("output", toJson output)])
      ?_ (fun output => encodeFixedBytes (leftLength + rightLength) output)
      (fun output => encodeFixedBytes_preservesOutputCapacityFrame (leftLength + rightLength) output)
    intro output
    apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
    all_goals
      simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
        Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
        Lean.ToJson.toJson]
      rfl

private theorem lowerByteAtFromBytes_preservesOutputCapacityFrame
    (index : Nat) (bytes : String) :
    PreservesOutputCapacityFrame (lowerByteAtFromBytes index bytes) := by
  unfold lowerByteAtFromBytes
  exact cachedScalarOutput_match_bind_preservesOutputCapacityFrame
    ("nth", [bytes], some index) "nth"
    (fun output => [
      ("bytes", toJson bytes),
      ("index", toJson index),
      ("output", toJson output)])
    (by
      intro output
      exact instruction_scalarOutputDefinitions "nth"
        [("bytes", toJson bytes), ("index", toJson index), ("output", toJson output)]
        (by rfl) ⟨by decide, by decide, by decide⟩ (by
          simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
            Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
            Lean.ToJson.toJson]
          rfl))
    encodeByte encodeByte_preservesOutputCapacityFrame

theorem Internal.lowerFixedByteAt_preservesOutputCapacityFrame
    (length index : Nat) (value : ByteOperands) :
    PreservesOutputCapacityFrame (lowerFixedByteAt length index value) := by
  intro state
  by_cases inRange : index < length
  · by_cases packed : value.packed
    · have pipeline : PreservesOutputCapacityFrame (do
        let chunks ← byteChunks length value
        let input ← lowerFixedBytesFromChunks length chunks
        lowerByteAtFromBytes index input) := by
        apply bind_preservesOutputCapacityFrame _ _
          (byteChunks_preservesOutputCapacityFrame length value)
        intro chunks
        apply bind_preservesOutputCapacityFrame _ _
          (lowerFixedBytesFromChunks_preservesOutputCapacityFrame length chunks)
        intro input
        exact lowerByteAtFromBytes_preservesOutputCapacityFrame index input
      simpa [lowerFixedByteAt, Nat.not_le_of_lt inRange, packed] using pipeline state
    · by_cases count : value.values.length = length
      · simpa [lowerFixedByteAt, Nat.not_le_of_lt inRange, packed, count] using
          (pure_preservesOutputCapacityFrame (value.values[index]! : String) state)
      · simpa [lowerFixedByteAt, Nat.not_le_of_lt inRange, packed, count] using
          (rejectThenPure_preservesOutputCapacityFrame "byte leaf count mismatch"
            ("0x00" : String) state)
  · simpa [lowerFixedByteAt, Nat.le_of_not_gt inRange] using
      (rejectThenPure_preservesOutputCapacityFrame "byte index is out of range"
        ("0x00" : String) state)

theorem Internal.lowerRawFixedByteAt_preservesOutputCapacityFrame
    (length index : Nat) (bytes : String) :
    PreservesOutputCapacityFrame (lowerRawFixedByteAt length index bytes) := by
  intro state
  by_cases inRange : index < length
  · simpa [lowerRawFixedByteAt, Nat.not_le_of_lt inRange] using
      (lowerByteAtFromBytes_preservesOutputCapacityFrame index bytes state)
  · simpa [lowerRawFixedByteAt, Nat.le_of_not_gt inRange] using
      (rejectThenPure_preservesOutputCapacityFrame "byte index is out of range"
        ("0x00" : String) state)

theorem Internal.lowerReversedBytes32ByteAt_preservesOutputCapacityFrame
    (index : Nat) (value : ByteOperands) :
    PreservesOutputCapacityFrame (lowerReversedBytes32ByteAt index value) := by
  intro state
  by_cases inRange : index < 32
  · simpa [lowerReversedBytes32ByteAt, Nat.not_le_of_lt inRange] using
      (lowerFixedByteAt_preservesOutputCapacityFrame 32 (31 - index) value state)
  · simpa [lowerReversedBytes32ByteAt, Nat.le_of_not_gt inRange] using
      (rejectThenPure_preservesOutputCapacityFrame "byte index is out of range"
        ("0x00" : String) state)

theorem Internal.lowerForeignToBytes_preservesOutputCapacityFrame
    (kind : Foreign.Kind) (value : String) :
    PreservesOutputCapacityFrame (lowerForeignToBytes kind value) := by
  unfold lowerForeignToBytes
  apply cachedScalarOutput_match_bind_preservesOutputCapacityFrame _ "to_bytes"
    (fun output => [("input", toJson value), ("output", toJson output)])
  · intro output
    exact instruction_scalarOutputDefinitions "to_bytes"
      [("input", toJson value), ("output", toJson output)]
      (by rfl) ⟨by decide, by decide, by decide⟩ (by
        simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
          Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
          Lean.ToJson.toJson]
        rfl)
  · intro output
    exact encodeFixedBytes_preservesOutputCapacityFrame kind.byteLength output

end Noctium.Backend.Zkir
