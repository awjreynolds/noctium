import Noctium.Backend.Zkir.PointCapacity
import Noctium.Backend.Zkir.Digests

namespace Noctium.Backend.Zkir

open Lean
open Internal

def Internal.lowerFixedBytesFromChunks (length : Nat) (chunks : List String) : LowerM String := do
  if length == 0 then
    rejectLowering "native Bytes0 values are not supported"
    return "0x00"
  let key : ExpressionKey := ("bytes_from_natives", chunks, some length)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit "bytes_from_natives" [("inputs", toJson chunks), ("len", toJson length), ("output", toJson output)]
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.encodeFixedBytes (length : Nat) (bytes : String) : LowerM ByteOperands := do
  if length == 32 then
    let (low, high) ← encodeBytes32 bytes
    return {values := [low, high], packed := true}
  let keys := (List.range (Noctium.bytesChunkCount length)).map fun index =>
    (("encode_bytes:" ++ toString length, [bytes], some index) : ExpressionKey)
  let outputs ← encodeCachedOutputs "bytes_into_natives" "bytes" bytes keys
  pure {values := outputs, packed := true}

theorem Internal.encodeFixedBytes_preservesOutputCapacityFrame (length : Nat) (bytes : String) :
    PreservesOutputCapacityFrame (encodeFixedBytes length bytes) := by
  unfold encodeFixedBytes
  split
  · apply bind_preservesOutputCapacityFrame _ _
      (encodeBytes32_preservesOutputCapacityFrame bytes)
    intro result
    exact pure_preservesOutputCapacityFrame _
  · apply bind_preservesOutputCapacityFrame _ _
      (encodeCachedOutputs_preservesOutputCapacityFrame _ _ _ _
        (bytesIntoNativesInstruction_outputDefinitions bytes))
    intro result
    exact pure_preservesOutputCapacityFrame _

def Internal.lowerAlignedDigestFresh (algorithm : String) (alignment : Json)
    (operands : List String) (key : ExpressionKey) : LowerM String := do
  let output ← fresh
  emit algorithm [
    ("alignment", alignment),
    ("inputs", toJson operands),
    ("output", toJson output)]
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

private theorem lowerAlignedDigestFresh_preservesOutputCapacityFrame (algorithm : String)
    (alignment : Json) (operands : List String) (key : ExpressionKey)
    (ordinary : algorithm ≠ "encode" ∧ algorithm ≠ "bytes_into_natives" ∧
      algorithm ≠ "into_coordinates") :
    PreservesOutputCapacityFrame (lowerAlignedDigestFresh algorithm alignment operands key) := by
  intro state
  simp [lowerAlignedDigestFresh, fresh, emit, StateT.run_bind, StateT.run_get,
    StateT.run_modify, StateT.run_set, toJson, List.toJson, Array.toJson]
  let output := "%v" ++ state.next.repr
  let fields := [
    ("alignment", alignment),
    ("inputs", toJson operands),
    ("output", toJson output)]
  let emitted := instruction algorithm
    [("alignment", alignment), ("inputs", Json.arr (operands.map Json.str).toArray),
      ("output", Json.str output)]
  change OutputCapacityFrame state
    {state with
      next := state.next + 1
      instructions := state.instructions.push emitted
      expressions := (key, output) :: state.expressions}
  have opcodeOk : Native.stringField (instruction algorithm fields) "op" = .ok algorithm := by
    simp [fields, Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
      Lean.ToJson.toJson]
    rfl
  have outputOk : (Native.stringField (instruction algorithm fields) "output").isOk = true := by
    simp [fields, Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Lean.ToJson.toJson]
    rfl
  have outputCount := instruction_scalarOutputDefinitions algorithm fields opcodeOk ordinary outputOk
  have emittedCount : Native.outputDefinitionsInInstruction emitted = 1 := by
    simpa [emitted, fields, output, toJson, List.toJson, Array.toJson] using outputCount
  refine OutputCapacityFrame.of_instruction_push emitted ?_ rfl ?_
  · change state.next ≤ state.next + 1
    omega
  rw [emittedCount]
  change state.next + 1 - state.next ≤ 1
  omega

def Internal.lowerAlignedDigest (algorithm : String) (outputLength : Nat)
    (alignment : Json) (operands : List String) (key : ExpressionKey) : LowerM ByteOperands := do
  let output ← match (← get).expressions.lookup key with
    | some existing => pure existing
    | none => lowerAlignedDigestFresh algorithm alignment operands key
  encodeFixedBytes outputLength output

theorem Internal.lowerAlignedDigest_preservesOutputCapacityFrame (algorithm : String)
    (outputLength : Nat) (alignment : Json) (operands : List String) (key : ExpressionKey)
    (ordinary : algorithm ≠ "encode" ∧ algorithm ≠ "bytes_into_natives" ∧
      algorithm ≠ "into_coordinates") :
    PreservesOutputCapacityFrame (lowerAlignedDigest algorithm outputLength alignment operands key) := by
  intro state
  cases hit : state.expressions.lookup key with
  | some output =>
    have frame := encodeFixedBytes_preservesOutputCapacityFrame outputLength output state
    simpa [lowerAlignedDigest, hit, StateT.run_bind, StateT.run_get] using frame
  | none =>
    have frame : PreservesOutputCapacityFrame (do
      let output ← lowerAlignedDigestFresh algorithm alignment operands key
      encodeFixedBytes outputLength output) := by
      apply bind_preservesOutputCapacityFrame _ _
        (lowerAlignedDigestFresh_preservesOutputCapacityFrame algorithm alignment operands key ordinary)
      intro output
      exact encodeFixedBytes_preservesOutputCapacityFrame outputLength output
    simpa [lowerAlignedDigest, hit, StateT.run_bind, StateT.run_get] using (frame state)

/-- Hash one fixed byte preimage. FAB consumes chunks in the reverse of Encode
order. Empty preimages use empty alignment and no operands, never Bytes0. -/
def Internal.lowerFixedByteHash (algorithm : String) (length outputLength : Nat)
    (value : ByteOperands) : LowerM ByteOperands := do
  let operands := (← byteChunks length value).reverse
  let alignment := if length == 0 then Json.arr #[] else Json.arr #[Json.mkObj [
    ("tag", toJson ("atom" : String)),
    ("value", Json.mkObj [("tag", toJson ("bytes" : String)), ("length", toJson length)])]]
  lowerAlignedDigest algorithm outputLength alignment operands (algorithm, operands, some length)

theorem Internal.lowerFixedByteHash_preservesOutputCapacityFrame
    (algorithm : String) (length outputLength : Nat) (value : ByteOperands)
    (ordinary : algorithm ≠ "encode" ∧ algorithm ≠ "bytes_into_natives" ∧
      algorithm ≠ "into_coordinates") :
    PreservesOutputCapacityFrame (lowerFixedByteHash algorithm length outputLength value) := by
  unfold lowerFixedByteHash
  apply bind_preservesOutputCapacityFrame _ _ (byteChunks_preservesOutputCapacityFrame length value)
  intro chunks
  exact lowerAlignedDigest_preservesOutputCapacityFrame algorithm outputLength _ _ _ ordinary

def Internal.lowerForeignToBytes (kind : Foreign.Kind) (value : String) : LowerM ByteOperands := do
  let key : ExpressionKey := ("foreign_to_bytes:" ++ kind.nativeName, [value], none)
  let output ← match (← get).expressions.lookup key with
    | some existing => pure existing
    | none => do
      let output ← fresh
      emit "to_bytes" [("input", toJson value), ("output", toJson output)]
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output
  encodeFixedBytes kind.byteLength output

def Internal.lowerForeignFromBytes (kind : Foreign.Kind) (length : Nat) (value : ByteOperands) : LowerM String := do
  if let .point _ := kind then
    unless length == kind.byteLength do
      rejectLowering "foreign point decoding requires the curve's exact byte length"
  let chunks ← byteChunks length value
  if length == 0 then return ← lowerForeignConstant kind (Foreign.encodeField kind 0)
  let bytes ← lowerFixedBytesFromChunks length chunks
  let key : ExpressionKey := ("foreign_from_bytes:" ++ kind.nativeName, [bytes], some length)
  let output ← match (← get).expressions.lookup key with
    | some existing => pure existing
    | none => do
      let output ← fresh
      emit "from_bytes" [("bytes", toJson bytes), ("type", toJson kind.nativeName), ("output", toJson output)]
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output
  if let .point _ := kind then
    let roundtrip ← lowerForeignToBytes kind output
    for (original, encoded) in chunks.zip roundtrip.values do assertEqual original encoded
  pure output

def Internal.lowerFixedReverse (length : Nat) (value : ByteOperands) : LowerM ByteOperands := do
  if length == 0 then return {values := []}
  let input ← lowerFixedBytesFromChunks length (← byteChunks length value)
  let key : ExpressionKey := ("reverse", [input], none)
  let output ← match (← get).expressions.lookup key with
    | some existing => pure existing
    | none => do
      let output ← fresh
      emit "reverse" [("bytes", toJson input), ("output", toJson output)]
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output
  encodeFixedBytes length output

def Internal.lowerFixedSlice (length start end_ : Nat) (value : ByteOperands) : LowerM ByteOperands := do
  if !(start ≤ end_ && end_ ≤ length) then
    rejectLowering "byte slice is out of range"
    return {values := []}
  if start == end_ then return {values := []}
  if !value.packed then
    if value.values.length != length then
      rejectLowering "byte leaf count mismatch"
    return {values := (value.values.drop start).take (end_ - start)}
  let input ← lowerFixedBytesFromChunks length (← byteChunks length value)
  let key : ExpressionKey := ("slice:" ++ toString start, [input], some (end_ - start))
  let output ← match (← get).expressions.lookup key with
    | some existing => pure existing
    | none => do
      let output ← fresh
      emit "slice" [("bytes", toJson input), ("start", toJson start),
        ("len", toJson (end_ - start)), ("output", toJson output)]
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output
  encodeFixedBytes (end_ - start) output

def Internal.lowerFixedConcat (leftLength rightLength : Nat)
    (left right : ByteOperands) : LowerM ByteOperands := do
  if leftLength == 0 then return right
  if rightLength == 0 then return left
  if !left.packed && !right.packed then
    if left.values.length != leftLength || right.values.length != rightLength then
      rejectLowering "byte leaf count mismatch"
    return {values := left.values ++ right.values}
  if leftLength % 31 == 0 then
    let leftChunks ← byteChunks leftLength left
    let rightChunks ← byteChunks rightLength right
    return {values := leftChunks ++ rightChunks, packed := true}
  let left ← lowerFixedBytesFromChunks leftLength (← byteChunks leftLength left)
  let right ← lowerFixedBytesFromChunks rightLength (← byteChunks rightLength right)
  let key : ExpressionKey := ("concat", [left, right], none)
  let output ← match (← get).expressions.lookup key with
    | some existing => pure existing
    | none => do
      let output ← fresh
      emit "concat" [("inputs", toJson [left, right]), ("output", toJson output)]
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output
  encodeFixedBytes (leftLength + rightLength) output

def Internal.lowerByteAtFromBytes (index : Nat) (bytes : String) : LowerM String := do
  let key : ExpressionKey := ("nth", [bytes], some index)
  let byte ← match (← get).expressions.lookup key with
    | some existing => pure existing
    | none => do
      let output ← fresh
      emit "nth" [("bytes", toJson bytes), ("index", toJson index), ("output", toJson output)]
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output
  encodeByte byte

def Internal.lowerFixedByteAt (length index : Nat) (value : ByteOperands) : LowerM String := do
  if index ≥ length then
    rejectLowering "byte index is out of range"
    return "0x00"
  if !value.packed then
    if value.values.length != length then
      rejectLowering "byte leaf count mismatch"
      return "0x00"
    return value.values[index]!
  let input ← lowerFixedBytesFromChunks length (← byteChunks length value)
  lowerByteAtFromBytes index input

def Internal.lowerRawFixedByteAt (length index : Nat) (bytes : String) : LowerM String := do
  if index ≥ length then
    rejectLowering "byte index is out of range"
    return "0x00"
  lowerByteAtFromBytes index bytes

/-- Projecting a fixed Bytes32 byte from its reversal maps to the source byte
at the mirrored index. Evaluate the byte operand before checking the index, as
the ordinary `byteAt` lowering does. -/
def Internal.lowerReversedBytes32ByteAt (index : Nat) (value : ByteOperands) : LowerM String := do
  if index ≥ 32 then
    rejectLowering "byte index is out of range"
    return "0x00"
  lowerFixedByteAt 32 (31 - index) value

def Internal.nativeTypeName : Ty → String
  | .native => "Scalar<BLS12-381>"
  | .jubjubScalar => "Scalar<Jubjub>"
  | .jubjubPoint => "Point<Jubjub>"
  | .foreign kind => kind.nativeName
  | _ => "Unsupported"

def Internal.lowerFromBytes32 (target : Ty) (values : List String) : LowerM String := do
  let (low31, highByte) ← bytes32Chunks values
  let bytes ← lowerBytesFromChunks low31 highByte
  let typeName := nativeTypeName target
  let key : ExpressionKey := ("from_bytes:" ++ typeName, [bytes], none)
  let output ← match (← get).expressions.lookup key with
    | some existing => pure existing
    | none => do
      let output ← fresh
      emit "from_bytes" [
        ("bytes", toJson bytes),
        ("type", toJson typeName),
        ("output", toJson output)]
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output
  if target == .jubjubPoint then do
    let (roundtripLow, roundtripHigh) ← lowerToBytes32 output
    let highEq ← binary "test_eq" highByte roundtripHigh
    emit "assert" [("cond", toJson highEq)]
    let lowEq ← binary "test_eq" low31 roundtripLow
    emit "assert" [("cond", toJson lowEq)]
  pure output

def Internal.lowerFromBytes (target : Ty) (length : Nat) (value : ByteOperands) : LowerM String := do
  let chunks ← byteChunks length value
  if length == 0 then
    match target with
    | .native => pure "0x00"
    | .jubjubScalar => lowerJubjubScalarFromNative "0x00"
    | _ => do
      rejectLowering "fromBytes supports only Native and JubjubScalar"
      pure "0x00"
  else
    match target with
    | .native | .jubjubScalar => do
      let bytes ← lowerFixedBytesFromChunks length chunks
      let typeName := nativeTypeName target
      let key : ExpressionKey := ("from_bytes:" ++ typeName, [bytes], none)
      match (← get).expressions.lookup key with
      | some existing => pure existing
      | none => do
        let output ← fresh
        emit "from_bytes" [
          ("bytes", toJson bytes),
          ("type", toJson typeName),
          ("output", toJson output)]
        modify fun state => {state with expressions := (key, output) :: state.expressions}
        pure output
    | _ => do
      rejectLowering "fromBytes supports only Native and JubjubScalar"
      pure "0x00"

end Noctium.Backend.Zkir
