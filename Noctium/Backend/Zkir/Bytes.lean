import Noctium.Backend.Zkir.PointCapacity
import Noctium.Backend.Zkir.Digests

namespace Noctium.Backend.Zkir

open Lean
open Internal
open Noctium.Zkir (Atom Digest Gate Lane WrittenRow)

def Internal.lowerFixedBytesFromChunks (length : Nat) (chunks : List String) : LowerM String := do
  if length == 0 then
    rejectLowering "native Bytes0 values are not supported"
    return "0x00"
  let key : ExpressionKey := ("bytes_from_natives", chunks, some length)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit (.bytesFromNatives chunks length output)
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.encodeFixedBytes (length : Nat) (bytes : String) : LowerM ByteOperands := do
  if length == 32 then
    let (low, high) ← encodeBytes32 bytes
    return {values := [low, high], packed := true}
  let keys := (List.range (Noctium.bytesChunkCount length)).map fun index =>
    (("encode_bytes:" ++ toString length, [bytes], some index) : ExpressionKey)
  let outputs ← encodeCachedOutputs (.bytesIntoNatives bytes) keys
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
      (encodeCachedOutputs_preservesOutputCapacityFrame _ _ fun _ => rfl)
    intro result
    exact pure_preservesOutputCapacityFrame _

def Internal.lowerAlignedDigestFresh (kind : Digest) (alignment : List Atom)
    (operands : List String) (key : ExpressionKey) : LowerM String := do
  let output ← fresh
  emit (.digest kind alignment operands output)
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

private theorem lowerAlignedDigestFresh_preservesOutputCapacityFrame (kind : Digest)
    (alignment : List Atom) (operands : List String) (key : ExpressionKey) :
    PreservesOutputCapacityFrame (lowerAlignedDigestFresh kind alignment operands key) :=
  freshEmit_bind_preservesOutputCapacityFrame (.digest kind alignment operands) (fun _ => rfl) _
    fun _ _ => OutputCapacityFrame.of_sameInstructions rfl rfl

def Internal.lowerAlignedDigest (kind : Digest) (outputLength : Nat)
    (alignment : List Atom) (operands : List String) (key : ExpressionKey) : LowerM ByteOperands := do
  let output ← match (← get).expressions.lookup key with
    | some existing => pure existing
    | none => lowerAlignedDigestFresh kind alignment operands key
  encodeFixedBytes outputLength output

theorem Internal.lowerAlignedDigest_preservesOutputCapacityFrame (kind : Digest)
    (outputLength : Nat) (alignment : List Atom) (operands : List String) (key : ExpressionKey) :
    PreservesOutputCapacityFrame (lowerAlignedDigest kind outputLength alignment operands key) := by
  intro state
  cases hit : state.expressions.lookup key with
  | some output =>
    have frame := encodeFixedBytes_preservesOutputCapacityFrame outputLength output state
    simpa [lowerAlignedDigest, hit, StateT.run_bind, StateT.run_get] using frame
  | none =>
    have frame : PreservesOutputCapacityFrame (do
      let output ← lowerAlignedDigestFresh kind alignment operands key
      encodeFixedBytes outputLength output) := by
      apply bind_preservesOutputCapacityFrame _ _
        (lowerAlignedDigestFresh_preservesOutputCapacityFrame kind alignment operands key)
      intro output
      exact encodeFixedBytes_preservesOutputCapacityFrame outputLength output
    simpa [lowerAlignedDigest, hit, StateT.run_bind, StateT.run_get] using (frame state)

/-- Hash one fixed byte preimage. FAB consumes chunks in the reverse of Encode
order. Empty preimages use empty alignment and no operands, never Bytes0. -/
def Internal.lowerFixedByteHash (kind : Digest) (length outputLength : Nat)
    (value : ByteOperands) : LowerM ByteOperands := do
  let operands := (← byteChunks length value).reverse
  let alignment := if length == 0 then [] else [.bytes length]
  lowerAlignedDigest kind outputLength alignment operands (kind.opcode, operands, some length)

theorem Internal.lowerFixedByteHash_preservesOutputCapacityFrame
    (kind : Digest) (length outputLength : Nat) (value : ByteOperands) :
    PreservesOutputCapacityFrame (lowerFixedByteHash kind length outputLength value) := by
  unfold lowerFixedByteHash
  apply bind_preservesOutputCapacityFrame _ _ (byteChunks_preservesOutputCapacityFrame length value)
  intro chunks
  exact lowerAlignedDigest_preservesOutputCapacityFrame kind outputLength _ _ _

def Internal.lowerForeignToBytes (kind : Foreign.Kind) (value : String) : LowerM ByteOperands := do
  let key : ExpressionKey := ("foreign_to_bytes:" ++ kind.nativeName, [value], none)
  let output ← match (← get).expressions.lookup key with
    | some existing => pure existing
    | none => do
      let output ← fresh
      emit (.toBytes value output)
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
      emit (.fromBytes bytes kind.nativeName output)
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
      emit (.reverse input output)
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
      emit (.slice input start (end_ - start) output)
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
      emit (.concat [left, right] output)
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output
  encodeFixedBytes (leftLength + rightLength) output

def Internal.lowerByteAtFromBytes (index : Nat) (bytes : String) : LowerM String := do
  let key : ExpressionKey := ("nth", [bytes], some index)
  let byte ← match (← get).expressions.lookup key with
    | some existing => pure existing
    | none => do
      let output ← fresh
      emit (.nth bytes index output)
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
      emit (.fromBytes bytes typeName output)
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output
  if target == .jubjubPoint then do
    let (roundtripLow, roundtripHigh) ← lowerToBytes32 output
    let highEq ← binary .testEq highByte roundtripHigh
    emit (.assert highEq)
    let lowEq ← binary .testEq low31 roundtripLow
    emit (.assert lowEq)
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
        emit (.fromBytes bytes typeName output)
        modify fun state => {state with expressions := (key, output) :: state.expressions}
        pure output
    | _ => do
      rejectLowering "fromBytes supports only Native and JubjubScalar"
      pure "0x00"

end Noctium.Backend.Zkir
