import Noctium.Backend.Zkir.ScalarCapacity

namespace Noctium.Backend.Zkir

open Lean
open Internal
open Noctium.Zkir (Atom Digest Gate Lane WrittenRow)

/-- Emit the two Native limbs of one Bytes32 value. The native validator reads
both names from this instruction's `outputs` vector. -/
def Internal.encodeBytes32Fresh (bytes : String) : LowerM (String × String) := do
  let lowKey : ExpressionKey := ("encode_bytes32", [bytes], some 0)
  let highKey : ExpressionKey := ("encode_bytes32", [bytes], some 1)
  let low ← fresh
  let high ← fresh
  emit (.bytesIntoNatives bytes [low, high])
  modify fun state => {state with expressions :=
    (lowKey, low) :: (highKey, high) :: state.expressions}
  pure (low, high)

private theorem encodeBytes32Fresh_preservesOutputCapacityFrame (bytes : String) :
    PreservesOutputCapacityFrame (encodeBytes32Fresh bytes) := by
  intro state
  refine OutputCapacityFrame.of_instruction_push (.row (.bytesIntoNatives bytes
    [s!"%v{state.next}", s!"%v{state.next + 1}"])) ?_ rfl ?_
  · change state.next ≤ state.next + 1 + 1
    omega
  · rw [Emitted.write, written_outputs]
    change state.next + 1 + 1 - state.next ≤ 2
    omega

/-- Emit the one native SHA-256 result before encoding its Bytes32 chunks. -/
def Internal.lowerPersistentHashFresh (alignment : List Atom) (operands : List String)
    (hashKey : ExpressionKey) : LowerM String := do
  let output ← fresh
  emit (.digest .persistent alignment operands output)
  modify fun state => {state with expressions := (hashKey, output) :: state.expressions}
  pure output

private theorem lowerPersistentHashFresh_preservesOutputCapacityFrame
    (alignment : List Atom) (operands : List String) (hashKey : ExpressionKey) :
    PreservesOutputCapacityFrame (lowerPersistentHashFresh alignment operands hashKey) :=
  freshEmit_bind_preservesOutputCapacityFrame (.digest .persistent alignment operands)
    (fun _ => rfl) _ fun _ _ => OutputCapacityFrame.of_sameInstructions rfl rfl

def Internal.encodeBytes32 (bytes : String) : LowerM (String × String) := do
  let lowKey : ExpressionKey := ("encode_bytes32", [bytes], some 0)
  let highKey : ExpressionKey := ("encode_bytes32", [bytes], some 1)
  match ((← get).expressions.lookup lowKey, (← get).expressions.lookup highKey) with
  | (some low, some high) => pure (low, high)
  | _ => encodeBytes32Fresh bytes

theorem Internal.encodeBytes32_preservesOutputCapacityFrame (bytes : String) :
    PreservesOutputCapacityFrame (encodeBytes32 bytes) := by
  intro state
  let lowKey : ExpressionKey := ("encode_bytes32", [bytes], some 0)
  let highKey : ExpressionKey := ("encode_bytes32", [bytes], some 1)
  cases lowHit : state.expressions.lookup lowKey with
  | some low =>
    cases highHit : state.expressions.lookup highKey with
    | some high =>
      simp [encodeBytes32, lowKey, highKey, lowHit, highHit,
        StateT.run_bind, StateT.run_get, StateT.run_pure]
      exact OutputCapacityFrame.refl state
    | none =>
      simpa [encodeBytes32, lowKey, highKey, lowHit, highHit] using
        (encodeBytes32Fresh_preservesOutputCapacityFrame bytes state)
  | none =>
    cases highHit : state.expressions.lookup highKey with
    | some _ =>
      simpa [encodeBytes32, lowKey, highKey, lowHit, highHit] using
        (encodeBytes32Fresh_preservesOutputCapacityFrame bytes state)
    | none =>
      simpa [encodeBytes32, lowKey, highKey, lowHit, highHit] using
        (encodeBytes32Fresh_preservesOutputCapacityFrame bytes state)

/-- Emit/reuse one typed aligned SHA-256 operation and its typed byte-packing outputs.
The key includes the preimage kind, so identical field strings under different
FAB alignments never share a digest. The returned chunks use Encode order. -/
def Internal.lowerPersistentHash (preimageKind : String) (alignment : List Atom)
    (operands : List String) : LowerM (List String) := do
  let hashKey : ExpressionKey := ("persistent_hash:" ++ preimageKind, operands, none)
  let hashOutput ← match (← get).expressions.lookup hashKey with
    | some existing => pure existing
    | none => lowerPersistentHashFresh alignment operands hashKey
  let chunks ← encodeBytes32 hashOutput
  pure [chunks.1, chunks.2]

theorem Internal.lowerPersistentHash_preservesOutputCapacityFrame (preimageKind : String)
    (alignment : List Atom) (operands : List String) :
    PreservesOutputCapacityFrame (lowerPersistentHash preimageKind alignment operands) := by
  intro state
  let hashKey : ExpressionKey := ("persistent_hash:" ++ preimageKind, operands, none)
  cases hashHit : state.expressions.lookup hashKey with
  | some hashOutput =>
    have tailFrame : PreservesOutputCapacityFrame (do
      let chunks ← encodeBytes32 hashOutput
      pure [chunks.1, chunks.2]) := by
      apply bind_preservesOutputCapacityFrame _ _
        (encodeBytes32_preservesOutputCapacityFrame hashOutput)
      intro chunks
      exact pure_preservesOutputCapacityFrame [chunks.1, chunks.2]
    simpa [lowerPersistentHash, hashKey, hashHit, StateT.run_bind,
      StateT.run_get, StateT.run_pure] using tailFrame state
  | none =>
    have tailFrame : PreservesOutputCapacityFrame (do
      let hashOutput ← lowerPersistentHashFresh alignment operands hashKey
      let chunks ← encodeBytes32 hashOutput
      pure [chunks.1, chunks.2]) := by
      apply bind_preservesOutputCapacityFrame _ _
        (lowerPersistentHashFresh_preservesOutputCapacityFrame alignment operands hashKey)
      intro hashOutput
      apply bind_preservesOutputCapacityFrame _ _
        (encodeBytes32_preservesOutputCapacityFrame hashOutput)
      intro chunks
      exact pure_preservesOutputCapacityFrame [chunks.1, chunks.2]
    simpa [lowerPersistentHash, hashKey, hashHit, StateT.run_bind,
      StateT.run_get, StateT.run_pure] using tailFrame state

def Internal.encodeByte (byte : String) : LowerM String := do
  let key : ExpressionKey := ("encode_byte", [byte], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit (.encode byte [output])
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.lowerToBytes32Bytes (value : String) : LowerM String := do
  let bytesKey : ExpressionKey := ("to_bytes", [value], none)
  match (← get).expressions.lookup bytesKey with
    | some existing => pure existing
    | none => do
      let output ← fresh
      emit (.toBytes value output)
      modify fun state => {state with expressions := (bytesKey, output) :: state.expressions}
      pure output

def Internal.lowerToBytes32 (value : String) : LowerM (String × String) := do
  let bytes ← lowerToBytes32Bytes value
  encodeBytes32 bytes

def Internal.bytes32Chunks (values : List String) : LowerM (String × String) := do
  match values.length with
  | 2 => pure (values[0]!, values[1]!)
  | 32 => pure (← packBytes (values.take 31), values[31]!)
  | _ => do
    rejectLowering "Bytes32 source has wrong aligned encoding"
    pure ("0x00", "0x00")

def Internal.lowerBytesFromChunks (low31 highByte : String) : LowerM String := do
  let key : ExpressionKey := ("bytes_from_natives", [low31, highByte], some 32)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit (.bytesFromNatives [low31, highByte] 32 output)
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.byteChunks (length : Nat) (bytes : ByteOperands) : LowerM (List String) := do
  if bytes.packed then
    if bytes.values.length != Noctium.bytesChunkCount length then
      rejectLowering "byte chunk count mismatch"
    pure bytes.values
  else if bytes.values.length != length then
    rejectLowering "byte leaf count mismatch"
    pure []
  else
    (List.range (Noctium.bytesChunkCount length)).mapM fun index =>
      packBytes ((bytes.values.drop (index * 31)).take 31)

theorem Internal.listMapM_preservesOutputCapacityFrame_of_mem (items : List α)
    (operation : α → LowerM β)
    (preserves : ∀ item ∈ items, PreservesOutputCapacityFrame (operation item)) :
    PreservesOutputCapacityFrame (items.mapM operation) := by
  induction items with
  | nil => exact pure_preservesOutputCapacityFrame []
  | cons item rest ih =>
    simp only [List.mapM_cons]
    apply bind_preservesOutputCapacityFrame _ _ (preserves item (by simp))
    intro output
    apply bind_preservesOutputCapacityFrame _ _
      (ih (fun value member => preserves value (List.mem_cons_of_mem _ member)))
    intro outputs
    exact pure_preservesOutputCapacityFrame (output :: outputs)

theorem Internal.listMapM_preservesOutputCapacityFrame (items : List α)
    (operation : α → LowerM β) (preserves : ∀ item, PreservesOutputCapacityFrame (operation item)) :
    PreservesOutputCapacityFrame (items.mapM operation) :=
  listMapM_preservesOutputCapacityFrame_of_mem items operation (fun item _ => preserves item)

private theorem packBytesRecAux_preservesOutputCapacityFrame (zeroCount : Nat)
    (bytes : List String) :
    PreservesOutputCapacityFrame (packBytesRecAux zeroCount bytes) := by
  induction bytes generalizing zeroCount with
  | nil =>
    rw [packBytesRecAux.eq_1]
    exact pure_preservesOutputCapacityFrame "0x00"
  | cons byte rest ih =>
    rw [packBytesRecAux.eq_2]
    by_cases zeroByte : byte == "0x00"
    · simp [zeroByte]
      exact ih (zeroCount + 1)
    · simp [zeroByte]
      apply bind_preservesOutputCapacityFrame _ _ (ih 0)
      intro suffix
      by_cases zeroSuffix : suffix == "0x00"
      · have suffixEq : suffix = "0x00" := eq_of_beq zeroSuffix
        simp [suffixEq]
        exact scalePackedBytes_preservesOutputCapacityFrame _ byte
      · have suffixNe : suffix ≠ "0x00" := by
          intro equal
          apply zeroSuffix
          simp [equal]
        simp [suffixNe]
        apply bind_preservesOutputCapacityFrame _ _
          (ordinaryBinary_preservesOutputCapacityFrame .mul "0x0001" suffix
           )
        intro shifted
        apply bind_preservesOutputCapacityFrame _ _
          (binaryAdd_preservesOutputCapacityFrame byte shifted)
        intro packed
        exact scalePackedBytes_preservesOutputCapacityFrame _ packed

private theorem packBytesRec_preservesOutputCapacityFrame (bytes : List String) :
    PreservesOutputCapacityFrame (packBytesRec bytes) := by
  simpa [packBytesRec] using packBytesRecAux_preservesOutputCapacityFrame 0 bytes

theorem Internal.packBytes_preservesOutputCapacityFrame (bytes : List String) :
    PreservesOutputCapacityFrame (packBytes bytes) := by
  unfold packBytes
  split
  · exact pure_preservesOutputCapacityFrame _
  · exact packBytesRec_preservesOutputCapacityFrame bytes

theorem Internal.rejectThenPure_preservesOutputCapacityFrame (message : String) (value : α) :
    PreservesOutputCapacityFrame (do rejectLowering message; pure value) := by
  apply bind_preservesOutputCapacityFrame _ _ (rejectLowering_preservesOutputCapacityFrame message)
  intro _
  exact pure_preservesOutputCapacityFrame value

theorem Internal.byteChunks_preservesOutputCapacityFrame (length : Nat) (bytes : ByteOperands) :
    PreservesOutputCapacityFrame (byteChunks length bytes) := by
  intro state
  cases packed : bytes.packed with
  | false =>
    by_cases count : bytes.values.length = length
    · have mapped := listMapM_preservesOutputCapacityFrame
        (List.range (Noctium.bytesChunkCount length))
        (fun index => packBytes ((bytes.values.drop (index * 31)).take 31))
        (by intro index; exact packBytes_preservesOutputCapacityFrame _)
      simpa [byteChunks, packed, count] using mapped state
    · simpa [byteChunks, packed, count] using
        (rejectThenPure_preservesOutputCapacityFrame "byte leaf count mismatch"
          ([] : List String) state)
  | true =>
    by_cases count : bytes.values.length = Noctium.bytesChunkCount length
    · simpa [byteChunks, packed, count] using
        (pure_preservesOutputCapacityFrame bytes.values state)
    · simpa [byteChunks, packed, count] using
        (rejectThenPure_preservesOutputCapacityFrame "byte chunk count mismatch"
          bytes.values state)

end Noctium.Backend.Zkir
