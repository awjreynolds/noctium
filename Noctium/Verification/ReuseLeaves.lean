import Noctium.Verification.ReusePacking
import Noctium.Verification.ReuseBytes

/-! Byte leaf reuse. A slice, concatenation or byte of a value held as byte
leaves takes the leaves and emits no row. This file proves that the native byte
rows of the general path would give the same field values. -/
namespace Noctium.Verification.ReuseLeaves

open Lean Noctium.Backend Zkir ReuseSemantics ReuseCache ReuseKeys ReuseTrace ReuseHelpers
  ReuseRuns ReusePacking

open Noctium.Backend.Zkir.Internal (packBytes byteChunks lowerFixedBytesFromChunks encodeFixedBytes lowerFixedSlice
  lowerFixedConcat lowerFixedByteAt lowerByteAtFromBytes encodeByte lowerReversedBytes32ByteAt
  encodeCachedOutputs lowerFixedReverse lowerToBytes32 lowerToBytes32Bytes encodeBytes32)

/-- The field holding 31 bytes from each chunk, first bytes first. -/
def chunkValues (xs : List Nat) : List Value :=
  (List.range (bytesChunkCount xs.length)).map fun index =>
    .native (Native.littleEndian ((xs.drop (index * 31)).take 31))

/-- The native fixed-byte rows on strings of 1 to `limit` bytes. -/
structure ByteRows (evaluate : Evaluator) (limit : Nat) : Prop extends Arithmetic evaluate where
  fromNatives : ∀ xs, 0 < xs.length → xs.length ≤ limit → (∀ x ∈ xs, x < 256) →
    evaluate {op := some (.str "bytes_from_natives"), len := some (toJson xs.length)}
      {inputs := some (chunkValues xs)} = some [.bytes xs.length xs]
  intoNatives : ∀ xs, 0 < xs.length → xs.length ≤ limit → (∀ x ∈ xs, x < 256) →
    evaluate {op := some (.str "bytes_into_natives")} {bytes := some [.bytes xs.length xs]} =
      some (chunkValues xs)
  slice : ∀ xs start count, 0 < count → start + count ≤ xs.length → xs.length ≤ limit →
    (∀ x ∈ xs, x < 256) →
    evaluate {op := some (.str "slice"), start := some (toJson start), len := some (toJson count)}
      {bytes := some [.bytes xs.length xs]} = some [.bytes count ((xs.drop start).take count)]
  concat : ∀ xs ys, 0 < xs.length → 0 < ys.length → xs.length + ys.length ≤ limit →
    (∀ x ∈ xs ++ ys, x < 256) →
    evaluate {op := some (.str "concat")}
      {inputs := some [.bytes xs.length xs, .bytes ys.length ys]} =
        some [.bytes (xs.length + ys.length) (xs ++ ys)]
  reverse : ∀ xs, 0 < xs.length → xs.length ≤ limit → (∀ x ∈ xs, x < 256) →
    evaluate {op := some (.str "reverse")} {bytes := some [.bytes xs.length xs]} =
      some [.bytes xs.length xs.reverse]
  toBytes : ∀ x, x < 256 → evaluate {op := some (.str "to_bytes")} {input := some [.native x]} =
    some [.bytes 32 (x :: List.replicate 31 0)]
  nth : ∀ xs index (inside : index < xs.length), xs.length ≤ limit → (∀ x ∈ xs, x < 256) →
    evaluate {op := some (.str "nth"), index := some (toJson index)}
      {bytes := some [.bytes xs.length xs]} = some [.uint 255 xs[index]]
  encodeByte : ∀ x, x < 256 → evaluate {op := some (.str "encode")}
    {input := some [.uint 255 x]} = some [.native x]

/-- What the texts of a byte operand read: one byte each, or one chunk each. -/
def held (packed : _root_.Bool) (xs : List Nat) : List Value :=
  if packed then chunkValues xs else xs.map .native

/-- The operand has the number of texts its form needs. -/
def Counted (value : ByteOperands) (length : Nat) : Prop :=
  value.values.length = if value.packed then bytesChunkCount length else length

section Rules

variable {evaluate : Evaluator} {limit : Nat} {layout : String → Json}

theorem runs_byteChunks (rules : Arithmetic evaluate) {value : ByteOperands} {xs : List Nat}
    (counted : Counted value xs.length) (small : ∀ x ∈ xs, x < 256) :
    Runs evaluate layout value.values (held value.packed xs) (byteChunks xs.length value)
      (chunkValues xs) fun out => out.length = bytesChunkCount xs.length := by
  unfold Counted at counted
  unfold byteChunks held
  cases packed : value.packed with
  | true =>
    simp only [packed, ite_true] at counted
    simp only [counted, bne_self_eq_false, Bool.false_eq_true, ite_true, ite_false]
    exact Runs.pure counted (fun _ member => .inl member) fun _ given => given
  | false =>
    simp only [packed, Bool.false_eq_true, ite_false] at counted
    simp only [counted, bne_self_eq_false, Bool.false_eq_true, ite_false]
    refine (Runs.each fun index _ => ?_).weaken fun out length => by simpa using length
    have part : ∀ x ∈ (xs.drop (index * 31)).take 31, x < 256 := fun x member =>
      small x (List.mem_of_mem_drop (List.mem_of_mem_take member))
    refine (runs_packBytes rules (by simp [counted]) part (by simp [Nat.min_le_left])).focus
      (fun _ member => .inl (List.mem_of_mem_drop (List.mem_of_mem_take member)))
      fun assignment given => ?_
    rw [List.map_take, List.map_drop]
    exact reads_take _ (reads_drop _ given)

theorem runs_fromChunks (rules : ByteRows evaluate limit) {xs : List Nat} {chunks : List String}
    (some_ : 0 < xs.length) (fits : xs.length ≤ limit) (small : ∀ x ∈ xs, x < 256) :
    Runs evaluate layout chunks (chunkValues xs) (lowerFixedBytesFromChunks xs.length chunks)
      [.bytes xs.length xs] fun _ => True := by
  have positive : xs.length ≠ 0 := by omega
  have keeps := keeps_fixedBytes (clean := True) (layout := layout) xs.length chunks
  rw [fixedBytes_shape _ _ positive] at keeps ⊢
  refine runs_row keeps (single_key (stem := "bytes_from_natives")
      (by show family "bytes_from_natives" = _; decide) (by decide))
    (fun out => bytesFromNatives_row layout out chunks xs.length) (fun assignment out given => ?_)
    (fun _ => ordinary_instruction (by simp) (by decide)) fun _ => instruction_real _ _
  rw [← rules.fromNatives xs some_ fits small]
  congr 1 <;>
    simp [operands, readField, instruction, field_mkObj, texts_list, given] <;> rfl

private theorem count_positive {length : Nat} (some_ : 0 < length) :
    0 < bytesChunkCount length := by
  unfold bytesChunkCount
  omega

theorem runs_encodeFixed (rules : ByteRows evaluate limit) {xs : List Nat} (bytes : String)
    (some_ : 0 < xs.length) (fits : xs.length ≤ limit) (small : ∀ x ∈ xs, x < 256) :
    Runs evaluate layout [bytes] [.bytes xs.length xs] (encodeFixedBytes xs.length bytes)
      (chunkValues xs) fun out => out.packed = true ∧ Counted out xs.length := by
  have gives : ∀ (assignment : Values) (outs : List String),
      readTexts assignment [bytes] = some [.bytes xs.length xs] →
      evaluate (parameters (instruction "bytes_into_natives"
          [("bytes", toJson bytes), ("outputs", toJson outs)]))
        (operands assignment (instruction "bytes_into_natives"
          [("bytes", toJson bytes), ("outputs", toJson outs)])) = some (chunkValues xs) := by
    intro assignment outs given
    rw [← rules.intoNatives xs some_ fits small]
    congr 1 <;>
      simp [operands, readField, instruction, field_mkObj, texts_string, given] <;> rfl
  have plain : Body.Plain ⟨"bytes_into_natives", [("bytes", toJson bytes)], true⟩ :=
    ⟨by simp, by simp⟩
  unfold encodeFixedBytes
  split
  · next whole =>
    have two : bytesChunkCount xs.length = 2 := by rw [beq_iff_eq.mp whole]; rfl
    let keys : List Zkir.ExpressionKey :=
      [("encode_bytes32", [bytes], some 0), ("encode_bytes32", [bytes], some 1)]
    have members : ∀ index (inside : index < keys.length), compound keys[index] = false ∧
        position keys[index] = index ∧ ∀ outs, keyRow layout keys[index] outs =
          instruction "bytes_into_natives" [("bytes", toJson bytes), ("outputs", toJson outs)] := by
      intro index inside
      have named : family "encode_bytes32" = "encode_bytes32" := by decide
      match index, inside with
      | 0, _ =>
        have group := group_key (key := ("encode_bytes32", [bytes], some 0)) named (by decide) rfl
        exact ⟨group.1, group.2, fun outs => encodeBytes32_row layout bytes outs 0⟩
      | 1, _ =>
        have group := group_key (key := ("encode_bytes32", [bytes], some 1)) named (by decide) rfl
        exact ⟨group.1, group.2, fun outs => encodeBytes32_row layout bytes outs 1⟩
    rw [encodeBytes32_shape, bind_assoc]
    refine (runs_group (keeps_group _ "bytes_into_natives" "bytes" (toJson bytes) _ (fun _ => rfl)
        members (by simp [fieldTexts, texts_string]))
      members (fun _ => rfl) plain (by decide) (by simp [keys, chunkValues, two]) gives).chain
      fun outs length => ⟨outs, _, fun _ member => .inl member, fun _ left _ => left, ?_⟩
    match outs, length with
    | [low, high], _ =>
      exact Runs.pure ⟨rfl, two.symm⟩ (fun _ member => .inl member) fun _ given => given
  · let keys : List Zkir.ExpressionKey := (List.range (bytesChunkCount xs.length)).map fun index =>
      ("encode_bytes:" ++ toString xs.length, [bytes], some index)
    have members : ∀ index (inside : index < keys.length), compound keys[index] = false ∧
        position keys[index] = index ∧ ∀ outs, keyRow layout keys[index] outs =
          instruction "bytes_into_natives" [("bytes", toJson bytes), ("outputs", toJson outs)] := by
      intro index inside
      simp only [keys, List.getElem_map, List.getElem_range]
      have group := tagged_group (operands := [bytes]) (index := index)
        (rest := toString xs.length) (name := "encode_bytes:" ++ toString xs.length)
        (stem := "encode_bytes") (by rfl) (by decide)
      exact ⟨group.1, group.2, fun outs => encodeBytes_row layout bytes outs xs.length index⟩
    refine (runs_group (keeps_group _ "bytes_into_natives" "bytes" (toJson bytes) _ (fun _ => rfl)
        members (by
        intro text member
        change text ∈ [bytes] ++ [] at member
        simpa using member)) members (fun _ => rfl) plain (by decide)
      (by simp [keys, chunkValues]) gives).chain
      fun outs length => ⟨outs, _, fun _ member => .inl member, fun _ left _ => left, ?_⟩
    exact Runs.pure ⟨rfl, by simpa [keys, Counted] using length⟩ (fun _ member => .inl member)
      fun _ given => given

theorem runs_sliceRow (rules : ByteRows evaluate limit) {xs : List Nat} {start count : Nat}
    (bytes : String) (some_ : 0 < count) (inside : start + count ≤ xs.length)
    (fits : xs.length ≤ limit) (small : ∀ x ∈ xs, x < 256) :
    Runs evaluate layout [bytes] [.bytes xs.length xs]
      (cachedRow ("slice:" ++ toString start, [bytes], some count) fun out => instruction "slice"
        [("bytes", toJson bytes), ("start", toJson start), ("len", toJson count),
          ("output", toJson out)])
      [.bytes count ((xs.drop start).take count)] fun _ => True := by
  refine runs_row (keeps_sliceRow bytes start count)
    (single_key (stem := "slice") (tagged (toString start) "slice" (by decide)).1 (by decide))
    (fun out => slice_row layout bytes out start count) (fun assignment out given => ?_)
    (fun _ => ordinary_instruction (by simp) (by decide)) fun _ => instruction_real _ _
  rw [← rules.slice xs start count some_ inside fits small]
  congr 1 <;>
    simp [operands, readField, instruction, field_mkObj, texts_string, given] <;> rfl

theorem runs_concatRow (rules : ByteRows evaluate limit) {xs ys : List Nat} (left right : String)
    (first : 0 < xs.length) (second : 0 < ys.length) (fits : xs.length + ys.length ≤ limit)
    (small : ∀ x ∈ xs ++ ys, x < 256) :
    Runs evaluate layout [left, right] [.bytes xs.length xs, .bytes ys.length ys]
      (cachedRow ("concat", [left, right], none) fun out => instruction "concat"
        [("inputs", toJson [left, right]), ("output", toJson out)])
      [.bytes (xs.length + ys.length) (xs ++ ys)] fun _ => True := by
  refine runs_row (keeps_concatRow left right)
    (single_key (stem := "concat") (by show family "concat" = _; decide) (by decide))
    (fun out => concat_row layout left right out) (fun assignment out given => ?_)
    (fun _ => ordinary_instruction (by simp) (by decide)) fun _ => instruction_real _ _
  rw [← rules.concat xs ys first second fits small]
  congr 1 <;>
    simp [operands, readField, instruction, field_mkObj, texts_list, given] <;> rfl

theorem runs_byteAt (rules : ByteRows evaluate limit) {xs : List Nat} {index : Nat}
    (bytes : String) (inside : index < xs.length) (fits : xs.length ≤ limit)
    (small : ∀ x ∈ xs, x < 256) :
    Runs evaluate layout [bytes] [.bytes xs.length xs] (lowerByteAtFromBytes index bytes)
      [.native xs[index]] fun _ => True := by
  rw [byteAt_shape]
  refine Runs.chain (middle := [.uint 255 xs[index]]) (fact := fun _ => True) ?_ fun byte _ =>
    ⟨[byte], _, fun _ member => .inl member, fun _ left _ => left, ?_⟩
  · refine runs_row (keeps_nthRow bytes index)
      (single_key (stem := "nth") (by show family "nth" = _; decide) (by decide))
      (fun out => nth_row layout bytes out index) (fun assignment out given => ?_)
      (fun _ => ordinary_instruction (by simp) (by decide)) fun _ => instruction_real _ _
    rw [← rules.nth xs index inside fits small]
    congr 1 <;>
      simp [operands, readField, instruction, field_mkObj, texts_string, given] <;> rfl
  · refine runs_row (key := ("encode_byte", [byte], none)) (row := fun out =>
        instruction "encode" [("input", toJson byte), ("outputs", toJson [out])])
      (keeps_encodeByte byte)
      (single_key (stem := "encode_byte") (by show family "encode_byte" = _; decide) (by decide))
      (fun out => encodeByte_row layout byte out) (fun assignment out given => ?_)
      (fun _ => ordinary_instruction (by simp) (by decide)) fun _ => instruction_real _ _
    rw [← rules.encodeByte xs[index] (small _ (List.getElem_mem inside))]
    congr 1 <;>
      simp [operands, readField, instruction, field_mkObj, texts_string, given] <;> rfl

/-- Decode an operand into one native byte string. -/
private theorem runs_whole (rules : ByteRows evaluate limit) {value : ByteOperands} {xs : List Nat}
    (counted : Counted value xs.length) (some_ : 0 < xs.length) (fits : xs.length ≤ limit)
    (small : ∀ x ∈ xs, x < 256) :
    Runs evaluate layout value.values (held value.packed xs) (do
      lowerFixedBytesFromChunks xs.length (← byteChunks xs.length value))
      [.bytes xs.length xs] fun _ => True :=
  (runs_byteChunks rules.toArithmetic counted small).chain fun chunks _ =>
    ⟨chunks, _, fun _ member => .inl member, fun _ left _ => left,
      runs_fromChunks rules some_ fits small⟩

/-- The general path of a slice: decode, slice natively and encode. -/
def nativeSlice (length start stop : Nat) (value : ByteOperands) :
    StateM LowerState ByteOperands := do
  let input ← lowerFixedBytesFromChunks length (← byteChunks length value)
  let output ← cachedRow ("slice:" ++ toString start, [input], some (stop - start)) fun out =>
    instruction "slice" [("bytes", toJson input), ("start", toJson start),
      ("len", toJson (stop - start)), ("output", toJson out)]
  encodeFixedBytes (stop - start) output

/-- The general path of a concatenation. -/
def nativeConcat (leftLength rightLength : Nat) (left right : ByteOperands) :
    StateM LowerState ByteOperands := do
  let first ← lowerFixedBytesFromChunks leftLength (← byteChunks leftLength left)
  let second ← lowerFixedBytesFromChunks rightLength (← byteChunks rightLength right)
  let output ← cachedRow ("concat", [first, second], none) fun out =>
    instruction "concat" [("inputs", toJson [first, second]), ("output", toJson out)]
  encodeFixedBytes (leftLength + rightLength) output

/-- The general path of a byte. -/
def nativeByteAt (length index : Nat) (value : ByteOperands) : StateM LowerState String := do
  let input ← lowerFixedBytesFromChunks length (← byteChunks length value)
  lowerByteAtFromBytes index input

/-- `operation` yields an operand of the bytes `ys`, as leaves or as chunks. -/
def Carries (evaluate : Evaluator) (layout : String → Json) (names : List String)
    (values : List Value) (operation : StateM LowerState ByteOperands) (ys : List Nat) : Prop :=
  ∃ packed, Runs evaluate layout names values operation (held packed ys) fun out =>
    out.packed = packed ∧ Counted out ys.length

theorem sliced_length {xs : List Nat} {start stop : Nat} (ordered : start ≤ stop)
    (inside : stop ≤ xs.length) : ((xs.drop start).take (stop - start)).length = stop - start := by
  simp
  omega

theorem sliced_small {xs : List Nat} {start count : Nat} (small : ∀ x ∈ xs, x < 256) :
    ∀ x ∈ (xs.drop start).take count, x < 256 :=
  fun x member => small x (List.mem_of_mem_drop (List.mem_of_mem_take member))

theorem carries_nativeSlice (rules : ByteRows evaluate limit) {value : ByteOperands}
    {xs : List Nat} {start stop : Nat} (counted : Counted value xs.length)
    (ordered : start < stop) (inside : stop ≤ xs.length) (fits : xs.length ≤ limit)
    (small : ∀ x ∈ xs, x < 256) :
    Carries evaluate layout value.values (held value.packed xs)
      (nativeSlice xs.length start stop value) ((xs.drop start).take (stop - start)) := by
  have length := sliced_length (Nat.le_of_lt ordered) inside
  unfold nativeSlice
  rw [← bind_assoc]
  refine ⟨true, (runs_whole rules counted (by omega) fits small).chain fun input _ =>
    ⟨[input], _, fun _ member => .inl member, fun _ left _ => left, ?_⟩⟩
  refine (runs_sliceRow rules input (by omega) (by omega) fits small).chain fun output _ =>
    ⟨[output], _, fun _ member => .inl member, fun _ left _ => left, ?_⟩
  have encoded := runs_encodeFixed (layout := layout) rules output
    (xs := (xs.drop start).take (stop - start)) (by omega) (by omega) (sliced_small small)
  rw [length] at encoded ⊢
  exact encoded

/-- A leaf slice takes the leaves in range. It emits no row. -/
theorem leaf_slice {value : ByteOperands} {length start stop : Nat}
    (leaves : value.packed = false) (counted : Counted value length)
    (ordered : start < stop) (inside : stop ≤ length) :
    lowerFixedSlice length start stop value =
      pure {values := (value.values.drop start).take (stop - start)} := by
  have different : (start == stop) = false := by simp; omega
  have before : decide (start ≤ stop) = true := by simp; omega
  have within : decide (stop ≤ length) = true := by simp; omega
  have width : value.values.length = length := by simpa [Counted, leaves] using counted
  simp [lowerFixedSlice, before, within, different, leaves, width]

/-- A slice of any operand carries exactly the sliced bytes. -/
theorem carries_slice (rules : ByteRows evaluate limit) {value : ByteOperands}
    {xs : List Nat} {start stop : Nat} (counted : Counted value xs.length)
    (ordered : start ≤ stop) (inside : stop ≤ xs.length) (fits : xs.length ≤ limit)
    (small : ∀ x ∈ xs, x < 256) :
    Carries evaluate layout value.values (held value.packed xs)
      (lowerFixedSlice xs.length start stop value) ((xs.drop start).take (stop - start)) := by
  by_cases empty : start = stop
  · subst empty
    refine ⟨false, ?_⟩
    have shape : lowerFixedSlice xs.length start start value = pure {values := []} := by
      simp [lowerFixedSlice, inside]
    rw [shape, Nat.sub_self, List.take_zero]
    exact Runs.pure ⟨rfl, rfl⟩ (fun _ member => nomatch member) fun _ _ => rfl
  · have strict : start < stop := by omega
    cases packed : value.packed with
    | true =>
      rw [slice_shape _ _ _ _ ⟨strict, inside⟩ packed, ← packed]
      exact carries_nativeSlice rules counted strict inside fits small
    | false =>
      rw [leaf_slice packed counted strict inside]
      have length := sliced_length ordered inside
      have width : value.values.length = xs.length := by simpa [Counted, packed] using counted
      refine ⟨false, Runs.pure ⟨rfl, ?_⟩ (fun _ member =>
        .inl (List.mem_of_mem_drop (List.mem_of_mem_take member))) fun assignment given => ?_⟩
      · simp [Counted, width]
      · simp only [held, Bool.false_eq_true, ite_false] at given ⊢
        rw [List.map_take, List.map_drop]
        exact reads_take _ (reads_drop _ given)

private theorem chunks_append {xs ys : List Nat} (aligned : xs.length % 31 = 0) :
    chunkValues xs ++ chunkValues ys = chunkValues (xs ++ ys) := by
  have first : bytesChunkCount xs.length = xs.length / 31 := by unfold bytesChunkCount; omega
  have total : bytesChunkCount (xs ++ ys).length =
      bytesChunkCount xs.length + bytesChunkCount ys.length := by
    unfold bytesChunkCount
    simp only [List.length_append]
    omega
  unfold chunkValues
  rw [total, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun index member => ?_
    have inside := List.mem_range.mp member
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  · refine List.map_congr_left fun index _ => ?_
    have start : (bytesChunkCount xs.length + index) * 31 = xs.length + index * 31 := by omega
    simp only [Function.comp, start, List.drop_append, Nat.le_add_right, List.drop_eq_nil_of_le,
      Nat.add_sub_cancel_left, List.nil_append]

private theorem reads_both {assignment : Values} {left right : ByteOperands} {xs ys : List Nat}
    (counted : Counted left xs.length)
    (given : readTexts assignment (left.values ++ right.values) =
      some (held left.packed xs ++ held right.packed ys)) :
    readTexts assignment left.values = some (held left.packed xs) ∧
      readTexts assignment right.values = some (held right.packed ys) := by
  obtain ⟨first, second, same, one, two⟩ := reads_append.mp given
  have width : (held left.packed xs).length = first.length := by
    rw [reads_length one, counted]
    unfold held
    split <;> simp [chunkValues]
  obtain ⟨rfl, rfl⟩ := List.append_inj same width
  exact ⟨one, two⟩

theorem carries_nativeConcat (rules : ByteRows evaluate limit) {left right : ByteOperands}
    {xs ys : List Nat} (leftCounted : Counted left xs.length)
    (rightCounted : Counted right ys.length) (first : 0 < xs.length) (second : 0 < ys.length)
    (fits : xs.length + ys.length ≤ limit) (small : ∀ x ∈ xs ++ ys, x < 256) :
    Carries evaluate layout (left.values ++ right.values)
      (held left.packed xs ++ held right.packed ys)
      (nativeConcat xs.length ys.length left right) (xs ++ ys) := by
  have low : ∀ x ∈ xs, x < 256 := fun x member => small x (List.mem_append_left _ member)
  have high : ∀ x ∈ ys, x < 256 := fun x member => small x (List.mem_append_right _ member)
  unfold nativeConcat
  rw [← bind_assoc]
  refine ⟨true, ((runs_whole rules leftCounted first (by omega) low).focus
    (fun _ member => .inl (List.mem_append_left _ member))
    fun assignment given => (reads_both leftCounted given).1).chain fun one _ =>
      ⟨one :: right.values, .bytes xs.length xs :: held right.packed ys, ?_, ?_, ?_⟩⟩
  · intro text member
    rcases List.mem_cons.mp member with rfl | old
    · exact .inl (List.mem_singleton_self _)
    · exact .inr (.inl (List.mem_append_right _ old))
  · exact fun assignment new given => reads_cons.mpr
      ⟨_, _, rfl, reads_one.mp new, (reads_both leftCounted given).2⟩
  rw [← bind_assoc]
  refine ((runs_whole rules rightCounted second (by omega) high).focus
    (fun _ member => .inl (List.mem_cons_of_mem _ member)) fun assignment given => ?_).chain
      fun two _ => ⟨[one, two], [.bytes xs.length xs, .bytes ys.length ys], ?_, ?_, ?_⟩
  · obtain ⟨_, _, same, _, rest⟩ := reads_cons.mp given
    cases same
    exact rest
  · intro text member
    rcases List.mem_cons.mp member with rfl | new
    · exact .inr (.inl (by simp))
    · exact .inl new
  · intro assignment new given
    obtain ⟨_, _, same, old, _⟩ := reads_cons.mp given
    cases same
    exact reads_cons.mpr ⟨_, _, rfl, old, new⟩
  refine (runs_concatRow rules one two first second fits small).chain fun output _ =>
    ⟨[output], _, fun _ member => .inl member, fun _ left _ => left, ?_⟩
  have encoded := runs_encodeFixed (layout := layout) rules output (xs := xs ++ ys)
    (by simp; omega) (by simpa using fits) small
  rw [List.length_append] at encoded ⊢
  exact encoded

/-- A concatenation of any two operands carries exactly the joined bytes. -/
theorem carries_concat (rules : ByteRows evaluate limit) {left right : ByteOperands}
    {xs ys : List Nat} (leftCounted : Counted left xs.length)
    (rightCounted : Counted right ys.length) (fits : xs.length + ys.length ≤ limit)
    (small : ∀ x ∈ xs ++ ys, x < 256) :
    Carries evaluate layout (left.values ++ right.values)
      (held left.packed xs ++ held right.packed ys)
      (lowerFixedConcat xs.length ys.length left right) (xs ++ ys) := by
  by_cases first : xs.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero first
    refine ⟨right.packed, ?_⟩
    have shape : lowerFixedConcat ([] : List Nat).length ys.length left right = pure right := rfl
    rw [shape]
    exact Runs.pure ⟨rfl, rightCounted⟩ (fun _ member => .inl (List.mem_append_right _ member))
      fun assignment given => (reads_both leftCounted given).2
  by_cases second : ys.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero second
    refine ⟨left.packed, ?_⟩
    have shape : lowerFixedConcat xs.length ([] : List Nat).length left right = pure left := by
      simp [lowerFixedConcat, first]
    rw [shape, List.append_nil]
    exact Runs.pure ⟨rfl, leftCounted⟩ (fun _ member => .inl (List.mem_append_left _ member))
      fun assignment given => (reads_both leftCounted given).1
  by_cases leaves : left.packed = false ∧ right.packed = false
  · have leftWidth : left.values.length = xs.length := by
      simpa [Counted, leaves.1] using leftCounted
    have rightWidth : right.values.length = ys.length := by
      simpa [Counted, leaves.2] using rightCounted
    have shape : lowerFixedConcat xs.length ys.length left right =
        pure {values := left.values ++ right.values} := by
      simp [lowerFixedConcat, first, second, leaves, leftWidth, rightWidth]
    rw [shape]
    refine ⟨false, Runs.pure ⟨rfl, by simp [Counted, leftWidth, rightWidth]⟩
      (fun _ member => .inl member) fun assignment given => ?_⟩
    show readTexts assignment (left.values ++ right.values) = _
    simpa [held, leaves] using given
  have packed : left.packed = true ∨ right.packed = true := by
    cases one : left.packed <;> cases two : right.packed <;> simp_all
  by_cases aligned : xs.length % 31 = 0
  · have low : ∀ x ∈ xs, x < 256 := fun x member => small x (List.mem_append_left _ member)
    have high : ∀ x ∈ ys, x < 256 := fun x member => small x (List.mem_append_right _ member)
    have shape : lowerFixedConcat xs.length ys.length left right = (do
        let leftChunks ← byteChunks xs.length left
        let rightChunks ← byteChunks ys.length right
        pure {values := leftChunks ++ rightChunks, packed := true}) := by
      have general : (!left.packed && !right.packed) = false := by
        rcases packed with same | same <;> simp [same]
      simp [lowerFixedConcat, first, second, aligned, general]
    rw [shape]
    refine ⟨true, ((runs_byteChunks rules.toArithmetic leftCounted low).focus
      (fun _ member => .inl (List.mem_append_left _ member))
      fun assignment given => (reads_both leftCounted given).1).chain fun one oneLength =>
        ⟨one ++ right.values, chunkValues xs ++ held right.packed ys, ?_, ?_, ?_⟩⟩
    · exact fun text member => (List.mem_append.mp member).imp_right fun old =>
        .inl (List.mem_append_right _ old)
    · exact fun assignment new given => reads_append.mpr
        ⟨_, _, rfl, new, (reads_both leftCounted given).2⟩
    have split : ∀ assignment, readTexts assignment (one ++ right.values) =
          some (chunkValues xs ++ held right.packed ys) →
        readTexts assignment one = some (chunkValues xs) ∧
          readTexts assignment right.values = some (held right.packed ys) :=
      fun assignment given => reads_both (left := ⟨one, true⟩) (xs := xs) oneLength given
    refine ((runs_byteChunks rules.toArithmetic rightCounted high).focus
      (fun _ member => .inl (List.mem_append_right _ member))
      fun assignment given => (split assignment given).2).chain fun two twoLength =>
        ⟨one ++ two, chunkValues xs ++ chunkValues ys, ?_, ?_, ?_⟩
    · intro text member
      rcases List.mem_append.mp member with old | new
      · exact .inr (.inl (List.mem_append_left _ old))
      · exact .inl new
    · exact fun assignment new given => reads_append.mpr
        ⟨_, _, rfl, (split assignment given).1, new⟩
    · refine Runs.pure ⟨rfl, ?_⟩ (fun _ member => .inl member) fun assignment given => ?_
      · simp only [Counted, List.length_append, oneLength, twoLength, ite_true]
        unfold bytesChunkCount
        omega
      · show readTexts assignment (one ++ two) = some (chunkValues (xs ++ ys))
        rw [given, chunks_append aligned]
  · rw [concat_shape _ _ _ _ first second packed aligned]
    exact carries_nativeConcat rules leftCounted rightCounted (by omega) (by omega) fits small

/-- One byte of any operand is that source byte. -/
theorem runs_fixedByteAt (rules : ByteRows evaluate limit) {value : ByteOperands} {xs : List Nat}
    {index : Nat} (counted : Counted value xs.length) (inside : index < xs.length)
    (fits : xs.length ≤ limit) (small : ∀ x ∈ xs, x < 256) :
    Runs evaluate layout value.values (held value.packed xs)
        (lowerFixedByteAt xs.length index value) [.native xs[index]] (fun _ => True) ∧
      Runs evaluate layout value.values (held value.packed xs)
        (nativeByteAt xs.length index value) [.native xs[index]] fun _ => True := by
  have general : Runs evaluate layout value.values (held value.packed xs)
      (nativeByteAt xs.length index value) [.native xs[index]] fun _ => True := by
    unfold nativeByteAt
    rw [← bind_assoc]
    exact (runs_whole rules counted (by omega) fits small).chain fun input _ =>
      ⟨[input], _, fun _ member => .inl member, fun _ left _ => left,
        runs_byteAt rules input inside fits small⟩
  refine ⟨?_, general⟩
  have before : ¬ index ≥ xs.length := by omega
  cases packed : value.packed with
  | true =>
    rw [packed] at general
    unfold nativeByteAt at general
    simpa only [lowerFixedByteAt, before, packed, Bool.not_true, Bool.false_eq_true, ite_false]
      using general
  | false =>
    have width : value.values.length = xs.length := by simpa [Counted, packed] using counted
    simp only [lowerFixedByteAt, before, packed, Bool.not_false, ite_true, width, bne_self_eq_false,
      Bool.false_eq_true, ite_false]
    have here : index < value.values.length := by omega
    rw [getElem!_pos value.values index here]
    refine Runs.pure trivial (fun text member => .inl ?_) fun assignment given => ?_
    · rw [List.mem_singleton.mp member]
      exact List.getElem_mem here
    · refine reads_one.mpr ?_
      have found := reads_at given here (by simpa [held] using inside)
      simpa [held] using found

/-- Packing the operand gives the source chunks. -/
theorem Carries.chunks {names : List String} {values : List Value}
    {operation : StateM LowerState ByteOperands} {ys : List Nat}
    (carries : Carries evaluate layout names values operation ys) (rules : Arithmetic evaluate)
    (small : ∀ y ∈ ys, y < 256) :
    Runs evaluate layout names values (operation >>= byteChunks ys.length) (chunkValues ys)
      fun out => out.length = bytesChunkCount ys.length := by
  obtain ⟨packed, runs⟩ := carries
  refine runs.chain fun value facts => ⟨value.values, held packed ys, fun _ member => .inl member,
    fun _ left _ => left, ?_⟩
  have run := runs_byteChunks (layout := layout) rules facts.2 small
  rwa [facts.1] at run

/-- Reversing any operand carries the bytes in reverse. -/
theorem carries_reverse (rules : ByteRows evaluate limit) {value : ByteOperands} {xs : List Nat}
    (counted : Counted value xs.length) (some_ : 0 < xs.length) (fits : xs.length ≤ limit)
    (small : ∀ x ∈ xs, x < 256) :
    Carries evaluate layout value.values (held value.packed xs)
      (lowerFixedReverse xs.length value) xs.reverse := by
  rw [reverse_shape _ _ (by omega), ← bind_assoc]
  refine ⟨true, (runs_whole rules counted some_ fits small).chain fun input _ =>
    ⟨[input], _, fun _ member => .inl member, fun _ left _ => left, ?_⟩⟩
  refine Runs.chain (middle := [.bytes xs.length xs.reverse]) (fact := fun _ => True) ?_
    fun output _ => ⟨[output], _, fun _ member => .inl member, fun _ left _ => left, ?_⟩
  · refine runs_row (keeps_reverseRow input)
      (single_key (stem := "reverse") (by show family "reverse" = _; decide) (by decide))
      (fun out => reverse_row layout input out) (fun assignment out given => ?_)
      (fun _ => ordinary_instruction (by simp) (by decide)) fun _ => instruction_real _ _
    rw [← rules.reverse xs some_ fits small]
    congr 1 <;>
      simp [operands, readField, instruction, field_mkObj, texts_string, given] <;> rfl
  · have encoded := runs_encodeFixed (layout := layout) rules output (xs := xs.reverse)
      (by simpa using some_) (by simpa using fits) fun x member => small x (by simpa using member)
    rw [List.length_reverse] at encoded ⊢
    exact encoded

/-- A slice of byte leaves emits no row and replaces the native slice, and the
native slice replaces it. -/
theorem slice_reuse_exact (rules : ByteRows evaluate limit) {value : ByteOperands} {xs : List Nat}
    {start stop : Nat} (leaves : value.packed = false) (counted : Counted value xs.length)
    (ordered : start < stop) (inside : stop ≤ xs.length) (fits : xs.length ≤ limit)
    (small : ∀ x ∈ xs, x < 256) :
    let reused := lowerFixedSlice xs.length start stop value >>= byteChunks (stop - start)
    let native := nativeSlice xs.length start stop value >>= byteChunks (stop - start)
    (∀ state, ((lowerFixedSlice xs.length start stop value).run state).2 = state) ∧
      Replaces evaluate layout value.values (xs.map .native) reused native ∧
      Replaces evaluate layout value.values (xs.map .native) native reused := by
  have length := sliced_length (Nat.le_of_lt ordered) inside
  have one := (carries_slice (layout := layout) rules counted (Nat.le_of_lt ordered) inside fits
    small).chunks rules.toArithmetic (sliced_small small)
  have two := (carries_nativeSlice (layout := layout) rules counted ordered inside fits
    small).chunks rules.toArithmetic (sliced_small small)
  rw [leaves] at one two
  rw [length] at one two
  exact ⟨fun state => by rw [leaf_slice leaves counted ordered inside]; rfl,
    one.replaces two, two.replaces one⟩

/-- Joining any two operands replaces the native concatenation, and the native
one replaces it. Two leaf operands give leaves. A prefix that ends on a chunk
boundary keeps its chunks. -/
theorem concat_reuse_exact (rules : ByteRows evaluate limit) {left right : ByteOperands}
    {xs ys : List Nat} (leftCounted : Counted left xs.length)
    (rightCounted : Counted right ys.length) (first : 0 < xs.length) (second : 0 < ys.length)
    (fits : xs.length + ys.length ≤ limit) (small : ∀ x ∈ xs ++ ys, x < 256) :
    let names := left.values ++ right.values
    let values := held left.packed xs ++ held right.packed ys
    let reused := lowerFixedConcat xs.length ys.length left right >>=
      byteChunks (xs.length + ys.length)
    let native := nativeConcat xs.length ys.length left right >>=
      byteChunks (xs.length + ys.length)
    Replaces evaluate layout names values reused native ∧
      Replaces evaluate layout names values native reused := by
  have one := (carries_concat (layout := layout) rules leftCounted rightCounted fits
    small).chunks rules.toArithmetic small
  have two := (carries_nativeConcat (layout := layout) rules leftCounted rightCounted first second
    fits small).chunks rules.toArithmetic small
  rw [List.length_append] at one two
  exact ⟨one.replaces two, two.replaces one⟩

/-- Reading a byte from any operand replaces the native read, and the native
read replaces it. A leaf operand returns its leaf. -/
theorem byteAt_reuse_exact (rules : ByteRows evaluate limit) {value : ByteOperands}
    {xs : List Nat} {index : Nat} (counted : Counted value xs.length) (inside : index < xs.length)
    (fits : xs.length ≤ limit) (small : ∀ x ∈ xs, x < 256) :
    let reused := lowerFixedByteAt xs.length index value
    let native := nativeByteAt xs.length index value
    Replaces evaluate layout value.values (held value.packed xs) reused native ∧
      Replaces evaluate layout value.values (held value.packed xs) native reused :=
  have runs := runs_fixedByteAt rules counted inside fits small
  ⟨runs.1.replaces runs.2, runs.2.replaces runs.1⟩

/-- A byte of a reversed Bytes32 is the mirrored source byte, read directly or
after the native reverse. -/
theorem runs_reversedByte (rules : ByteRows evaluate limit) {value : ByteOperands}
    {xs : List Nat} {index : Nat} (counted : Counted value xs.length) (width : xs.length = 32)
    (inside : index < 32) (fits : 32 ≤ limit) (small : ∀ x ∈ xs, x < 256) :
    Runs evaluate layout value.values (held value.packed xs)
        (lowerReversedBytes32ByteAt index value) [.native xs[31 - index]] (fun _ => True) ∧
      Runs evaluate layout value.values (held value.packed xs)
        (lowerFixedReverse 32 value >>= lowerFixedByteAt 32 index) [.native xs[31 - index]]
          fun _ => True := by
  have mirrored : 31 - index < xs.length := by omega
  have one := (runs_fixedByteAt (layout := layout) rules counted mirrored (by omega) small).1
  obtain ⟨packed, reversed⟩ := carries_reverse (layout := layout) rules counted (by omega)
    (by omega) small
  have two := reversed.chain (next := lowerFixedByteAt 32 index)
    (results := [.native xs[31 - index]]) (last := fun _ => True) fun output facts =>
      ⟨output.values, held packed xs.reverse, fun _ member => .inl member, fun _ left _ => left, by
        have read := (runs_fixedByteAt (layout := layout) rules facts.2 (index := index)
          (by simpa [width] using inside) (by simpa [width] using fits)
          fun x member => small x (by simpa using member)).1
        simp only [List.getElem_reverse, List.length_reverse, width, facts.1] at read
        exact read⟩
  simp only [width] at one two
  have shape : lowerReversedBytes32ByteAt index value = lowerFixedByteAt 32 (31 - index) value := by
    have before : ¬ index ≥ 32 := by omega
    simp [lowerReversedBytes32ByteAt, before]
  exact ⟨shape ▸ one, two⟩

/-- A byte of a reversed Bytes32 reads the mirrored source byte. -/
theorem reversedByte_reuse_exact (rules : ByteRows evaluate limit) {value : ByteOperands}
    {xs : List Nat} {index : Nat} (counted : Counted value xs.length) (width : xs.length = 32)
    (inside : index < 32) (fits : 32 ≤ limit) (small : ∀ x ∈ xs, x < 256) :
    let reused := lowerReversedBytes32ByteAt index value
    let native := lowerFixedReverse 32 value >>= lowerFixedByteAt 32 index
    Replaces evaluate layout value.values (held value.packed xs) reused native ∧
      Replaces evaluate layout value.values (held value.packed xs) native reused :=
  have runs := runs_reversedByte rules counted width inside fits small
  ⟨runs.1.replaces runs.2, runs.2.replaces runs.1⟩

/-- The leaves of a native value known to be one byte. -/
def widenedLeaves (byte : String) : ByteOperands :=
  {values := byte :: List.replicate 31 "0x00"}

/-- The general Bytes32 encoding of a native value. -/
def nativeToBytes32 (value : String) : StateM LowerState ByteOperands := do
  let (low, high) ← lowerToBytes32 value
  pure {values := [low, high], packed := true}

theorem widened_small {x : Nat} (small : x < 256) :
    ∀ y ∈ x :: List.replicate 31 0, y < 256 := by
  intro y member
  rcases List.mem_cons.mp member with rfl | zero
  · exact small
  · rw [(List.mem_replicate.mp zero).2]
    decide

/-- The leaves of a value below 256 read its low byte and 31 zeros. -/
theorem runs_widenedLeaves (byte : String) (x : Nat) :
    Runs evaluate layout [byte] [.native x]
      (pure (widenedLeaves byte) : StateM LowerState ByteOperands)
      ((x :: List.replicate 31 0).map .native) fun out => out.packed = false ∧ Counted out 32 := by
  refine Runs.pure ⟨rfl, by simp [Counted, widenedLeaves]⟩ (fun text member => ?_)
    fun assignment given => ?_
  · rcases List.mem_cons.mp member with rfl | zero
    · exact .inl (List.mem_singleton_self _)
    · rw [(List.mem_replicate.mp zero).2]
      exact .inr Below.zero
  · have zeros : ∀ count, readTexts assignment (List.replicate count "0x00") =
        some ((List.replicate count 0).map .native) := by
      intro count
      induction count with
      | zero => rfl
      | succ count ih => exact reads_cons.mpr ⟨_, _, rfl, read_zero assignment, ih⟩
    exact reads_cons.mpr ⟨_, _, rfl, reads_one.mp given, zeros 31⟩

theorem carries_nativeToBytes32 (rules : ByteRows evaluate limit) (byte : String) {x : Nat}
    (small : x < 256) (fits : 32 ≤ limit) :
    Carries evaluate layout [byte] [.native x] (nativeToBytes32 byte)
      (x :: List.replicate 31 0) := by
  have shape : nativeToBytes32 byte = (do
      let output ← cachedRow ("to_bytes", [byte], none) fun out =>
        instruction "to_bytes" [("input", toJson byte), ("output", toJson out)]
      encodeFixedBytes 32 output) := by
    unfold nativeToBytes32 lowerToBytes32
    rw [toBytes_shape, bind_assoc]
    rfl
  rw [shape]
  refine ⟨true, Runs.chain (middle := [.bytes 32 (x :: List.replicate 31 0)])
    (fact := fun _ => True) ?_ fun output _ =>
      ⟨[output], _, fun _ member => .inl member, fun _ left _ => left, ?_⟩⟩
  · refine runs_row (toBytes_shape byte ▸ keeps_toBytes byte)
      (single_key (stem := "to_bytes") (by show family "to_bytes" = _; decide) (by decide))
      (fun out => toBytes_row layout byte out) (fun assignment out given => ?_)
      (fun _ => ordinary_instruction (by simp) (by decide)) fun _ => instruction_real _ _
    rw [← rules.toBytes x small]
    congr 1 <;>
      simp [operands, readField, instruction, field_mkObj, texts_string, given] <;> rfl
  · exact runs_encodeFixed rules output (xs := x :: List.replicate 31 0) (by simp)
      (by simpa using fits) (widened_small small)

/-- The leaves of a value below 256 replace its native Bytes32 encoding, and
the native encoding replaces them. -/
theorem widenedByte_reuse_exact (rules : ByteRows evaluate limit) (byte : String) {x : Nat}
    (small : x < 256) (fits : 32 ≤ limit) :
    let reused := (pure (widenedLeaves byte) : StateM LowerState ByteOperands) >>= byteChunks 32
    let native := nativeToBytes32 byte >>= byteChunks 32
    Replaces evaluate layout [byte] [.native x] reused native ∧
      Replaces evaluate layout [byte] [.native x] native reused := by
  have leaves : Carries evaluate layout [byte] [.native x] (pure (widenedLeaves byte))
      (x :: List.replicate 31 0) := ⟨false, runs_widenedLeaves byte x⟩
  have one := leaves.chunks rules.toArithmetic (widened_small small)
  have two := (carries_nativeToBytes32 (layout := layout) rules byte small fits).chunks
    rules.toArithmetic (widened_small small)
  exact ⟨one.replaces two, two.replaces one⟩

end Rules

end Noctium.Verification.ReuseLeaves
