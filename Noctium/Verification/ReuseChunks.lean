import Noctium.Verification.ReuseBits
import Noctium.Verification.ReuseLowering

/-! What a byte operand reads when its bytes arrive in packed chunks. Each chunk
stays below the bound its width allows, so the operand holds one byte string of
the length its type names. The bound comes from the rows that made the chunks:
a range check, a digest, a decoded string or a packed run of leaves. -/
namespace Noctium.Verification.ReuseChunks

open Lean Noctium.Backend Zkir ReuseSemantics ReuseCache ReuseKeys ReuseTrace ReuseHelpers
  ReuseRuns ReuseLeaves ReuseWhole ReuseBounds
open Noctium (bytesChunkCount bytesChunkWidth)

open Noctium.Zkir (Atom Digest Gate Lane WrittenRow)
open Noctium.Backend.Zkir.Internal (byteChunks encodeFixedBytes lowerFixedReverse lowerFixedSlice lowerFixedConcat
  lowerForeignToBytes lowerAlignedDigest lowerPersistentHash lowerToBytes32 lowerToBytes32Bytes
  encodeBytes32 selectOperands lowerFixedByteHash rejectLowering)

/-- How long the byte strings are that these rows return. Neither rule says which
bytes a row returns. The pinned `to_bytes` returns 33 bytes for a point on
secp256k1 or secp256r1, so the second rule is for an evaluator that refuses those
two here, as `nativeRows` does. Only a foreign conversion gives them to this row,
and the theorems leave out any program that has one. -/
structure Lengths (evaluate : Evaluator) : Prop where
  digest : ∀ op length alignment inputs outs,
    (op, length) ∈ [("persistent_hash", 32), ("sha512", 64), ("keccak256", 32)] →
      evaluate {op := some (.str op), alignment} {inputs} = some outs →
        ∃ xs : List Nat, xs.length = length ∧ (∀ x ∈ xs, x < 256) ∧ outs = [.bytes length xs]
  convert : ∀ input outs, evaluate {op := some (.str "to_bytes")} {input} = some outs →
    ∃ xs : List Nat, xs.length = 32 ∧ (∀ x ∈ xs, x < 256) ∧ outs = [.bytes 32 xs]

/-- What an evaluator must do for chunks to have a bound. -/
structure Sizes (evaluate : Evaluator) (limit : Nat) : Prop extends Lengths evaluate where
  bytes : ByteRows evaluate limit
  checks : CheckRules evaluate
  room : Noctium.maxBytesLength ≤ limit

/-- A cached conversion of a foreign value to bytes. Its row does not say which
type it converts, so nothing bounds the length of what it returns. -/
def convertsForeign (key : Zkir.ExpressionKey) : _root_.Bool := key.1.startsWith "foreign_to_bytes:"

/-- No accepted program ends here, or a foreign value was converted to bytes. -/
def Loose (state : LowerState) : Prop :=
  Rejected state ∨ ∃ entry ∈ state.expressions, convertsForeign entry.1 = true

theorem Loose.grows {before after : LowerState} (loose : Loose before)
    (grows : Grows before after) : Loose after :=
  loose.imp (·.grows grows) fun ⟨entry, member, foreign_⟩ => ⟨entry, grows.cache _ member, foreign_⟩

/-- What the texts read wherever the rows so far are accepted. -/
def Known (evaluate : Evaluator) (state : LowerState) (texts : List String)
    (kind : List Value → Prop) : Prop :=
  Loose state ∨ ∀ assignment, Accepts evaluate assignment state.instructions.toList →
    ∃ values, kind values ∧ readTexts assignment texts = some values

theorem Known.grows {evaluate : Evaluator} {before after : LowerState} {texts : List String}
    {kind : List Value → Prop} (known : Known evaluate before texts kind)
    (grows : Grows before after) : Known evaluate after texts kind :=
  known.imp (·.grows grows) fun reads assignment accepted =>
    reads assignment fun raw member => accepted raw (grows.member member)

/-- A byte operand holds one byte string of `length` bytes, whole or in chunks,
for every evaluator that meets the rules. -/
def Whole (state : LowerState) (length : Nat) (value : ByteOperands) : Prop :=
  Loose state ∨ ∀ evaluate limit, Sizes evaluate limit →
    Counted value length ∧ Known evaluate state value.values (Bytes value.packed length)

theorem Whole.grows {before after : LowerState} {length : Nat} {value : ByteOperands}
    (whole : Whole before length value) (grows : Grows before after) : Whole after length value :=
  whole.imp (·.grows grows) fun known evaluate limit sizes =>
    ⟨(known evaluate limit sizes).1, (known evaluate limit sizes).2.grows grows⟩

/-- A name for one native byte string of `length` bytes. -/
def Sized (state : LowerState) (length : Nat) (text : String) : Prop :=
  Loose state ∨ ∀ evaluate limit, Sizes evaluate limit → Known evaluate state [text]
    fun values => ∃ xs : List Nat, xs.length = length ∧ (∀ x ∈ xs, x < 256) ∧
      values = [.bytes length xs]

section Steps

variable {layout : String → Json} {evaluate : Evaluator} {limit : Nat}

/-- An operand of known kind goes through a step that carries bytes. -/
theorem whole_carried {names : List String} {kind : List Value → Prop} {length : Nat}
    {state : LowerState} {operation : StateM LowerState ByteOperands}
    (traced : Traced layout state) (below : ∀ text ∈ names, Below state.next text)
    (grows : Grows state (operation.run state).2)
    (given : Loose state ∨ ∀ evaluate limit, Sizes evaluate limit →
      Known evaluate state names kind ∧ (∃ values, kind values) ∧ ∀ values, kind values →
        ∃ ys : List Nat, ys.length = length ∧ (∀ y ∈ ys, y < 256) ∧
          Carries evaluate layout names values operation ys) :
    Whole (operation.run state).2 length (operation.run state).1 := by
  rcases given with loose | given
  · exact .inl (loose.grows grows)
  by_cases rejected : Rejected state
  · exact .inl (.inl (rejected.grows grows))
  refine .inr fun evaluate limit sizes => ?_
  obtain ⟨known, ⟨values, some_⟩, carries⟩ := given evaluate limit sizes
  constructor
  · obtain ⟨ys, rfl, _, _, runs⟩ := carries values some_
    exact (runs state traced rejected below).fact.2
  · refine known.imp (·.grows grows) fun reads assignment accepted => ?_
    obtain ⟨values, held, read⟩ := reads assignment fun raw member =>
      accepted raw (grows.member member)
    obtain ⟨ys, long, small, packed, runs⟩ := carries values held
    have run := runs state traced rejected below
    exact ⟨_, ⟨ys, long, small, by rw [run.fact.1]⟩, run.sound assignment accepted read⟩

private theorem zeros_small (length : Nat) : ∀ x ∈ List.replicate length 0, x < 256 :=
  fun x member => by rw [(List.mem_replicate.mp member).2]; decide

/-- Encoding a native byte string gives its chunks. -/
theorem whole_encode {length : Nat} {text : String} {state : LowerState}
    (traced : Traced layout state) (below : Below state.next text) (sized : Sized state length text)
    (some_ : 0 < length) (fits : length ≤ Noctium.maxBytesLength) :
    Whole ((encodeFixedBytes length text).run state).2 length
      ((encodeFixedBytes length text).run state).1 := by
  have inside : ∀ name ∈ [text], Below state.next name := by simpa using below
  refine whole_carried traced inside ((keeps_encodeFixedBytes (layout := layout) (clean := True)
    length text).at state traced (.inr trivial) inside).2.1
    (sized.imp_right fun known evaluate limit sizes => ⟨known evaluate limit sizes,
      ⟨_, List.replicate length 0, by simp, zeros_small length, rfl⟩, ?_⟩)
  rintro _ ⟨xs, rfl, small, rfl⟩
  exact ⟨xs, rfl, small, true, runs_encodeFixed sizes.bytes text some_
    (Nat.le_trans fits sizes.room) small⟩

private theorem whole_unary {first second : Nat} {value : ByteOperands} {state : LowerState}
    {operation : StateM LowerState ByteOperands} (traced : Traced layout state)
    (below : ∀ text ∈ value.values, Below state.next text) (whole : Whole state first value)
    (grows : Grows state (operation.run state).2)
    (carries : ∀ evaluate limit, Sizes evaluate limit → Counted value first →
      ∀ xs : List Nat, xs.length = first → (∀ x ∈ xs, x < 256) → ∃ ys : List Nat,
        ys.length = second ∧ (∀ y ∈ ys, y < 256) ∧
          Carries evaluate layout value.values (held value.packed xs) operation ys) :
    Whole (operation.run state).2 second (operation.run state).1 :=
  whole_carried traced below grows (whole.imp_right fun known evaluate limit sizes =>
    have here := known evaluate limit sizes
    ⟨here.2, Bytes.some _ _, fun _ ⟨xs, long, small, same⟩ =>
      same ▸ carries evaluate limit sizes here.1 xs long small⟩)

theorem whole_reverse {length : Nat} {value : ByteOperands} {state : LowerState}
    (traced : Traced layout state) (below : ∀ text ∈ value.values, Below state.next text)
    (whole : Whole state length value) (fits : length ≤ Noctium.maxBytesLength) :
    Whole ((lowerFixedReverse length value).run state).2 length
      ((lowerFixedReverse length value).run state).1 := by
  refine whole_unary traced below whole ((keeps_fixedReverse (layout := layout) (clean := True)
    length value).at state traced (.inr trivial) below).2.1 fun evaluate limit sizes counted xs
      long small => ?_
  subst long
  by_cases some_ : 0 < xs.length
  · exact ⟨xs.reverse, by simp, fun x member => small x (by simpa using member),
      carries_reverse sizes.bytes counted some_ (Nat.le_trans fits sizes.room) small⟩
  · obtain rfl := List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)
    exact ⟨[], rfl, small, false, Runs.pure ⟨rfl, rfl⟩ (fun _ member => nomatch member)
      fun _ _ => rfl⟩

theorem whole_slice {length start stop : Nat} {value : ByteOperands} {state : LowerState}
    (traced : Traced layout state) (below : ∀ text ∈ value.values, Below state.next text)
    (whole : Whole state length value) (ordered : start ≤ stop) (inside : stop ≤ length)
    (fits : length ≤ Noctium.maxBytesLength) :
    Whole ((lowerFixedSlice length start stop value).run state).2 (stop - start)
      ((lowerFixedSlice length start stop value).run state).1 := by
  refine whole_unary traced below whole ((keeps_fixedSlice (layout := layout) (clean := True)
    length start stop value).at state traced (.inr trivial) below).2.1
      fun evaluate limit sizes counted xs long small => ?_
  subst long
  exact ⟨_, sliced_length ordered inside, sliced_small small,
    carries_slice sizes.bytes counted ordered inside (Nat.le_trans fits sizes.room) small⟩

theorem whole_concat {first second : Nat} {left right : ByteOperands} {state : LowerState}
    (traced : Traced layout state)
    (below : ∀ text ∈ left.values ++ right.values, Below state.next text)
    (one : Whole state first left) (two : Whole state second right)
    (fits : first + second ≤ Noctium.maxBytesLength) :
    Whole ((lowerFixedConcat first second left right).run state).2 (first + second)
      ((lowerFixedConcat first second left right).run state).1 := by
  refine whole_carried traced below ((keeps_fixedConcat (layout := layout) (clean := True)
    first second left right).at state traced (.inr trivial) below).2.1
    (kind := Both (Bytes left.packed first) (Bytes right.packed second)) ?_
  rcases one with loose | one
  · exact .inl loose
  rcases two with loose | two
  · exact .inl loose
  refine .inr fun evaluate limit sizes => ?_
  have left_ := one evaluate limit sizes
  have right_ := two evaluate limit sizes
  refine ⟨?_, (Bytes.some _ _).elim fun xs held => (Bytes.some _ _).elim fun ys other =>
    ⟨_, xs, ys, held, other, rfl⟩, ?_⟩
  · rcases left_.2 with loose | reads
    · exact .inl loose
    rcases right_.2 with loose | others
    · exact .inl loose
    refine .inr fun assignment accepted => ?_
    obtain ⟨xs, held, read⟩ := reads assignment accepted
    obtain ⟨ys, other, seen⟩ := others assignment accepted
    exact ⟨_, ⟨xs, ys, held, other, rfl⟩, reads_append.mpr ⟨_, _, rfl, read, seen⟩⟩
  · rintro _ ⟨_, _, ⟨xs, rfl, low, rfl⟩, ⟨ys, rfl, high, rfl⟩, rfl⟩
    have small : ∀ x ∈ xs ++ ys, x < 256 := fun x member =>
      (List.mem_append.mp member).elim (low x) (high x)
    exact ⟨xs ++ ys, by simp, small, carries_concat sizes.bytes left_.1 right_.1
      (Nat.le_trans fits sizes.room) small⟩

/-- Leaves packed into chunks, or chunks as they are. -/
theorem whole_byteChunks {length : Nat} {value : ByteOperands} {state : LowerState}
    (traced : Traced layout state) (below : ∀ text ∈ value.values, Below state.next text)
    (whole : Whole state length value) :
    Whole ((byteChunks length value).run state).2 length
      {values := ((byteChunks length value).run state).1, packed := true} := by
  let operation : StateM LowerState ByteOperands := do
    return {values := ← byteChunks length value, packed := true}
  refine whole_unary (operation := operation) traced below whole ((keeps_byteChunks
    (layout := layout) (clean := True) length value).at state traced (.inr trivial) below).2.1
      fun evaluate limit sizes counted xs long small => ?_
  subst long
  exact ⟨xs, rfl, small, true, (runs_byteChunks sizes.bytes.toArithmetic counted small).chain
    fun chunks count => ⟨chunks, _, fun _ member => .inl member, fun _ left _ => left,
      Runs.pure ⟨rfl, count⟩ (fun _ member => .inl member) fun _ given => given⟩⟩

section Digits

/-- The bytes that chunks of 31 hold, lowest first. -/
def chunkBytes (length : Nat) (chunks : List Nat) : List Nat :=
  (List.range length).map fun index => chunks[index / 31]! / 256 ^ (index % 31) % 256

private theorem littleEndian_digits (value : Nat) : ∀ count,
    Native.littleEndian ((List.range count).map fun index => value / 256 ^ index % 256) =
      value % 256 ^ count
  | 0 => by simp [Native.littleEndian, Nat.mod_one]
  | count + 1 => by
    have rest := littleEndian_digits (value / 256) count
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Native.littleEndian, Function.comp_def, Nat.pow_zero, Nat.div_one, Nat.pow_succ]
    have shift : ∀ index, value / (256 ^ index * 256) = value / 256 / 256 ^ index := fun index => by
      rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
    simp only [shift, rest]
    rw [Nat.mul_comm (256 ^ count) 256, Nat.mod_mul]

/-- Chunks below their bounds are the chunks of one byte string. -/
theorem chunkBytes_values {length : Nat} {chunks : List Nat}
    (count : chunks.length = bytesChunkCount length)
    (small : ∀ index (inside : index < chunks.length),
      chunks[index] < 256 ^ bytesChunkWidth length index) :
    chunkValues (chunkBytes length chunks) = chunks.map .native := by
  have long : (chunkBytes length chunks).length = length := by simp [chunkBytes]
  refine List.ext_getElem (by simp [chunkValues, long, count]) fun index first second => ?_
  have inside : index < chunks.length := by simpa using second
  simp only [chunkValues, List.getElem_map, List.getElem_range, Value.native.injEq]
  have bound := small index inside
  have part : (((chunkBytes length chunks).drop (index * 31)).take 31) =
      (List.range (bytesChunkWidth length index)).map fun digit =>
        chunks[index] / 256 ^ digit % 256 := by
    refine List.ext_getElem (by simp [long, bytesChunkWidth]) fun digit left right => ?_
    have low : digit < 31 := by simp [bytesChunkWidth] at right; omega
    have place : (index * 31 + digit) / 31 = index ∧ (index * 31 + digit) % 31 = digit := by omega
    simp only [List.getElem_take, List.getElem_drop, chunkBytes, List.getElem_map,
      List.getElem_range, place.1, place.2, getElem!_pos chunks index inside]
  rw [part, littleEndian_digits, Nat.mod_eq_of_lt bound]

theorem chunkBytes_small (length : Nat) (chunks : List Nat) :
    ∀ x ∈ chunkBytes length chunks, x < 256 := fun x member => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  exact Nat.mod_lt _ (by decide)

/-- Each chunk of a byte string is below its bound. -/
theorem chunkValues_small {xs : List Nat} (small : ∀ x ∈ xs, x < 256) {index : Nat}
    (inside : index < (chunkValues xs).length) :
    ∃ x, x < 256 ^ bytesChunkWidth xs.length index ∧ (chunkValues xs)[index] = .native x := by
  refine ⟨Native.littleEndian ((xs.drop (index * 31)).take 31), ?_, by simp [chunkValues]⟩
  have width : ((xs.drop (index * 31)).take 31).length = bytesChunkWidth xs.length index := by
    simp [bytesChunkWidth]
  rw [← width]
  exact ScalarTermMeaning.littleEndian_lt_pow_of_bytes _ fun x member =>
    small x (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem listed {assignment : Values} : ∀ {texts : List String} {bound : Nat → Nat},
    (∀ index (inside : index < texts.length), ∃ x, x < bound index ∧
      readText assignment texts[index] = some (.native x)) →
    ∃ xs : List Nat, xs.length = texts.length ∧
      (∀ index (inside : index < xs.length), xs[index] < bound index) ∧
        readTexts assignment texts = some (xs.map .native)
  | [], _, _ => ⟨[], rfl, by simp, rfl⟩
  | text :: rest, bound, each => by
    obtain ⟨x, small, read⟩ := each 0 (by simp)
    obtain ⟨xs, long, others, held⟩ := listed (texts := rest) (bound := fun index =>
      bound (index + 1)) fun index inside => each (index + 1) (by simpa using inside)
    refine ⟨x :: xs, congrArg (· + 1) long, fun index inside => ?_,
      reads_cons.mpr ⟨_, _, rfl, read, held⟩⟩
    cases index with
    | zero => exact small
    | succ index => exact others index (by simpa using inside)

/-- Chunks that each read below their bound hold one byte string. -/
theorem whole_chunks {length : Nat} {values : List String} {state : LowerState}
    (count : values.length = bytesChunkCount length)
    (each : ∀ index (inside : index < values.length), ∀ evaluate limit, Sizes evaluate limit →
      Known evaluate state [values[index]] fun found =>
        ∃ x, x < 256 ^ bytesChunkWidth length index ∧ found = [.native x]) :
    Whole state length {values, packed := true} := by
  by_cases loose : Loose state
  · exact .inl loose
  refine .inr fun evaluate limit sizes => ⟨by simpa [Counted] using count, .inr ?_⟩
  intro assignment accepted
  have reads := fun index inside =>
    (each index inside evaluate limit sizes).resolve_left loose assignment accepted
  obtain ⟨xs, long, small, held⟩ := listed (fun index inside => by
    obtain ⟨_, ⟨x, small, rfl⟩, read⟩ := reads index inside
    exact ⟨x, small, reads_one.mp read⟩)
  exact ⟨_, ⟨chunkBytes length xs, by simp [chunkBytes], chunkBytes_small _ _, rfl⟩,
    held.trans (congrArg some (chunkBytes_values (long.trans count) small).symm)⟩

end Digits

section Rows

/-- The row behind a cached name, whether it was just emitted or found. -/
theorem cached_row {names : List String} {key : Zkir.ExpressionKey} {row : String → Json}
    (keeps : Keeps True layout names (cachedRow key row))
    (single : compound key = false ∧ position key = 0) {state : LowerState}
    (traced : Traced layout state) (below : ∀ text ∈ names, Below state.next text) :
    Rejected ((cachedRow key row).run state).2 ∨
      ∃ rest, Named ((cachedRow key row).run state).1 ∧
        keyRow layout key (((cachedRow key row).run state).1 :: rest) ∈
          ((cachedRow key row).run state).2.instructions.toList := by
  have after := (keeps.at state traced (.inr trivial) below).1
  have member : (key, ((cachedRow key row).run state).1) ∈
      ((cachedRow key row).run state).2.expressions := by
    cases hit : state.expressions.lookup key with
    | some out =>
      rw [cachedRow_hit hit]
      exact ScalarValidationMeaning.lookup_member hit
    | none =>
      rw [cachedRow_miss hit]
      exact List.mem_cons_self ..
  refine after.cache.imp_right fun justified => ?_
  obtain ⟨outs, slot, emitted⟩ := simple_row single.1 (justified _ _ member)
  rw [single.2] at slot
  cases outs with
  | nil => simp at slot
  | cons first rest =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at slot
    exact ⟨rest, (after.results _ _ member).named, slot ▸ emitted⟩

/-- A range check of a chunk's width bounds what the chunk reads. -/
theorem known_constrained {width : Nat} (some_ : 0 < width) (fits : width ≤ 31) (text : String)
    (state : LowerState) (sizes : Sizes evaluate limit) :
    Known evaluate ((constrainUnsigned (2 ^ (8 * width) - 1) text).run state).2 [text]
      fun found => ∃ x, x < 256 ^ width ∧ found = [.native x] := by
  have large : 2 ^ (8 * width) = 2 ^ (8 * width - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have positive : 0 < 2 ^ (8 * width - 1) := Nat.pow_pos (by decide)
  have log : (2 ^ (8 * width) - 1).log2 + 1 = 8 * width := by
    have low : 8 * width - 1 ≤ (2 ^ (8 * width) - 1).log2 :=
      (Nat.le_log2 (by omega)).mpr (by omega)
    have high : (2 ^ (8 * width) - 1).log2 < 8 * width :=
      (Nat.log2_lt (by omega)).mpr (by omega)
    omega
  have row : instruction "constrain_bits" [("val", toJson text), ("bits", toJson (8 * width))] ∈
      ((constrainUnsigned (2 ^ (8 * width) - 1) text).run state).2.instructions.toList := by
    have some_ : (2 ^ (8 * width) - 1 == 0) = false := by simp; omega
    have exact_ : (2 ^ (8 * width) - 1 + 1 == 2 ^ (8 * width)) = true := by simp; omega
    simp only [constrainUnsigned, some_, log, exact_]
    exact last_row (rows := state.instructions)
  refine .inr fun assignment accepted => ?_
  have run := row_run accepted row (by simp [isInput, opcode, instruction, field_mkObj, toJson])
  obtain ⟨x, small, same⟩ := sizes.checks.bits (readTexts assignment [text]) (8 * width) _
    (by omega) (by
      rw [← run]
      congr 1 <;> simp [parameters, operands, readField, instruction, field_mkObj, texts_string])
  exact ⟨_, ⟨x, by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; exact small, rfl⟩, same⟩

/-- Either arm of a select. -/
theorem known_select {bit yes no : String} {state : LowerState} {kind : List Value → Prop}
    (traced : Traced layout state) (below : ∀ text ∈ [bit, yes, no], Below state.next text)
    (sizes : Sizes evaluate limit) (first : Known evaluate state [yes] kind)
    (second : Known evaluate state [no] kind) :
    Known evaluate ((selectOperands bit yes no).run state).2
      [((selectOperands bit yes no).run state).1] kind := by
  by_cases same : yes = no
  · subst same
    simp only [selectOperands, beq_self_eq_true, ite_true]
    exact first
  have keeps := keeps_select (layout := layout) (clean := True) bit yes no
  have grows := (keeps.at state traced (.inr trivial) below).2.1
  rcases first.grows grows with loose | one
  · exact .inl loose
  rcases second.grows grows with loose | two
  · exact .inl loose
  rw [select_shape bit yes no same] at keeps grows one two ⊢
  rcases cached_row keeps (by plain_key "cond_select") traced below with rejected | ⟨_, named, row⟩
  · exact .inl (.inl rejected)
  revert row
  read_plain_key "cond_select"
  intro row
  refine .inr fun assignment accepted => ?_
  obtain ⟨xs, held, read⟩ := one assignment accepted
  obtain ⟨ys, other, seen⟩ := two assignment accepted
  have run := row_run accepted row (by simp [isInput, opcode, instruction, field_mkObj, toJson])
  obtain ⟨x, _, rfl, left, rfl⟩ : ∃ x xs', xs = x :: xs' ∧ readText assignment yes = some x ∧
      xs' = [] := by
    obtain ⟨x, rest, same, here, none⟩ := reads_cons.mp read
    cases none
    exact ⟨x, [], same, here, rfl⟩
  obtain ⟨y, _, rfl, right, rfl⟩ : ∃ y ys', ys = y :: ys' ∧ readText assignment no = some y ∧
      ys' = [] := by
    obtain ⟨y, rest, same, here, none⟩ := reads_cons.mp seen
    cases none
    exact ⟨y, [], same, here, rfl⟩
  have chosen := sizes.checks.select (readTexts assignment [bit]) x y _ (by
    rw [← run, ← read, ← seen]
    congr 1 <;> simp [parameters, operands, readField, instruction, field_mkObj, texts_string])
  have result := reads_one.mpr (named_read (values := assignment) named)
  rcases chosen with chosen | chosen
  · refine ⟨_, held, result.trans ?_⟩
    simpa [outputs, instruction, field_mkObj, texts_string] using chosen
  · refine ⟨_, other, result.trans ?_⟩
    simpa [outputs, instruction, field_mkObj, texts_string] using chosen

/-- Selects between two lists of chunks, each pair of one kind. -/
theorem known_selects {bit : String} (sizes : Sizes evaluate limit) :
    ∀ {pairs : List (String × String)} {kind : Nat → List Value → Prop} {state : LowerState},
      Traced layout state → Below state.next bit →
      (∀ pair ∈ pairs, Below state.next pair.1 ∧ Below state.next pair.2) →
      (∀ index (inside : index < pairs.length), Known evaluate state [pairs[index].1] (kind index) ∧
        Known evaluate state [pairs[index].2] (kind index)) →
      let step := (pairs.mapM fun pair => selectOperands bit pair.1 pair.2).run state
      step.1.length = pairs.length ∧ ∀ index (inside : index < step.1.length),
        Known evaluate step.2 [step.1[index]] (kind index)
  | [], _, _, _, _, _, _ => by
    simp only [List.mapM_nil]
    exact ⟨rfl, fun _ inside => absurd inside (Nat.not_lt_zero _)⟩
  | (yes, no) :: rest, kind, state, traced, chosen, below, known => by
    simp only [List.mapM_cons]
    have inside : ∀ text ∈ [bit, yes, no], Below state.next text := by
      have here := below (yes, no) (by simp)
      simpa using ⟨chosen, here.1, here.2⟩
    have first := known_select traced inside sizes (known 0 (by simp)).1 (known 0 (by simp)).2
    obtain ⟨middle, grows, _⟩ := (keeps_select (layout := layout) (clean := True) bit yes no).at
      state traced (.inr trivial) inside
    have others : ∀ pair ∈ rest,
        Below ((selectOperands bit yes no).run state).2.next pair.1 ∧
          Below ((selectOperands bit yes no).run state).2.next pair.2 := fun pair member =>
      have here := below pair (List.mem_cons_of_mem _ member)
      ⟨here.1.mono grows.next, here.2.mono grows.next⟩
    obtain ⟨long, each⟩ := known_selects sizes (kind := fun index => kind (index + 1)) middle
      (chosen.mono grows.next) others fun index inside =>
        have here := known (index + 1) (by simpa using inside)
        ⟨here.1.grows grows, here.2.grows grows⟩
    let names := bit :: rest.flatMap fun pair => [pair.1, pair.2]
    have selects : Keeps True layout names
        (rest.mapM fun pair => selectOperands bit pair.1 pair.2) := by
      refine Keeps.mapTexts fun pair member => (keeps_select bit pair.1 pair.2).fewer ?_
      intro text held
      simp only [List.mem_cons, List.not_mem_nil, or_false] at held
      rcases held with rfl | held
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨pair, member, by simpa using held⟩)
    have onward := selects.at
      _ middle (.inr trivial) (by
        intro text held
        rcases List.mem_cons.mp held with rfl | held
        · exact chosen.mono grows.next
        · obtain ⟨pair, member, inside⟩ := List.mem_flatMap.mp held
          have here := others pair member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
          rcases inside with rfl | rfl
          · exact here.1
          · exact here.2)
    refine ⟨congrArg (· + 1) long, fun index inside => ?_⟩
    cases index with
    | zero => exact first.grows onward.2.1
    | succ index => exact each index (Nat.lt_of_succ_lt_succ inside)

/-- Copies read what they copy. -/
theorem known_copies (sizes : Sizes evaluate limit) : ∀ {values : List String}
    {state : LowerState}, Traced layout state → (∀ text ∈ values, Below state.next text) →
      let step := (values.mapM fun value => unary .copy value).run state
      step.1.length = values.length ∧ (Loose step.2 ∨ ∀ assignment,
        Accepts evaluate assignment step.2.instructions.toList → ∀ found,
          readTexts assignment values = some found → readTexts assignment step.1 = some found)
  | [], _, _, _ => by
    simp only [List.mapM_nil]
    exact ⟨rfl, .inr fun _ _ _ read => read⟩
  | value :: rest, state, traced, below => by
    simp only [List.mapM_cons]
    have inside : ∀ text ∈ [value], Below state.next text := by simpa using below value (by simp)
    have keeps := keeps_copy (layout := layout) (clean := True) value
    obtain ⟨middle, grows, _⟩ := keeps.at state traced (.inr trivial) inside
    have others : ∀ text ∈ rest, Below ((unary .copy value).run state).2.next text :=
      fun text member => (below text (List.mem_cons_of_mem _ member)).mono grows.next
    obtain ⟨long, each⟩ := known_copies sizes middle others
    have copies : Keeps True layout rest (rest.mapM fun value => unary .copy value) :=
      Keeps.mapTexts fun text member => (keeps_copy text).weaken (by simpa using .inl member)
    have onward := (copies.at _ middle (.inr trivial) others).2.1
    refine ⟨congrArg (· + 1) long, ?_⟩
    rcases cached_row (key := ("copy", [value], none)) (row := fun out => instruction "copy"
        [("val", toJson value), ("output", toJson out)]) keeps (by plain_key "copy") traced inside
      with rejected | ⟨_, named, row⟩
    · exact .inl (.inl (rejected.grows onward))
    rcases each with loose | each
    · exact .inl loose
    revert row
    read_plain_key "copy"
    intro row
    refine .inr fun assignment accepted found read => ?_
    obtain ⟨x, xs, rfl, first, held⟩ := reads_cons.mp read
    have run := row_run accepted (onward.member row) (by
      simp [isInput, opcode, instruction, field_mkObj, toJson])
    have same := sizes.checks.copy x _ (by
      rw [← run, ← reads_one.mpr first]
      congr 1 <;> simp [parameters, operands, readField, instruction, field_mkObj, texts_string])
    refine reads_cons.mpr ⟨x, xs, rfl, ?_, each assignment accepted xs held⟩
    refine (named_read (values := assignment) named).trans ?_
    simpa [outputs, instruction, field_mkObj, texts_string] using same

/-- A result row that gives a byte string of a known length. -/
theorem sized_row {length : Nat} {names : List String} {key : Zkir.ExpressionKey}
    {row : String → Json} {state : LowerState} (traced : Traced layout state)
    (below : ∀ text ∈ names, Below state.next text)
    (keeps : Keeps True layout names (cachedRow key row))
    (single : compound key = false ∧ position key = 0)
    (gives : ∀ out rest rows, keyRow layout key (out :: rest) ∈ rows → ∀ evaluate limit,
      Sizes evaluate limit → ∀ assignment, Accepts evaluate assignment rows →
        ∃ xs : List Nat, xs.length = length ∧ (∀ x ∈ xs, x < 256) ∧
          assignment out = .bytes length xs) :
    Sized ((cachedRow key row).run state).2 length ((cachedRow key row).run state).1 := by
  rcases cached_row keeps single traced below with rejected | ⟨rest, named, row⟩
  · exact .inl (.inl rejected)
  refine .inr fun evaluate limit sizes => .inr fun assignment accepted => ?_
  obtain ⟨xs, long, small, same⟩ := gives _ rest _ row evaluate limit sizes assignment accepted
  exact ⟨_, ⟨xs, long, small, rfl⟩, reads_one.mpr ((named_read named).trans (congrArg some same))⟩

/-- A digest row gives the length of its digest. -/
theorem digest_gives {op : String} {length : Nat} {alignment : Json} {operands : List String}
    {out : String} {rows : List Json} (known : (op, length) ∈
      [("persistent_hash", 32), ("sha512", 64), ("keccak256", 32)])
    (row : instruction op [("alignment", alignment), ("inputs", toJson operands),
      ("output", toJson out)] ∈ rows) (sizes : Sizes evaluate limit) {assignment : Values}
    (accepted : Accepts evaluate assignment rows) : ∃ xs : List Nat, xs.length = length ∧
      (∀ x ∈ xs, x < 256) ∧ assignment out = .bytes length xs := by
  have run := row_run accepted row (by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at known
    rcases known with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      simp [isInput, opcode, instruction, field_mkObj, toJson])
  obtain ⟨xs, long, small, same⟩ := sizes.digest op length (some alignment)
    (readTexts assignment operands) _ known (by
      rw [← run]
      congr 1 <;> simp [ReuseSemantics.operands, readField, instruction, field_mkObj, texts_list]
        <;> rfl)
  exact ⟨xs, long, small, by simpa [outputs, instruction, field_mkObj, texts_string] using same⟩

theorem sized_toBytes {text : String} {state : LowerState} (traced : Traced layout state)
    (below : Below state.next text) :
    Sized ((lowerToBytes32Bytes text).run state).2 32
      ((lowerToBytes32Bytes text).run state).1 := by
  have keeps := keeps_toBytes (layout := layout) (clean := True) text
  rw [toBytes_shape] at keeps ⊢
  refine sized_row traced (by simpa using below) keeps (by plain_key "to_bytes") ?_
  intro out rest rows row evaluate limit sizes assignment accepted
  revert row
  read_plain_key "to_bytes"
  intro row
  have run := row_run accepted row (by simp [isInput, opcode, instruction, field_mkObj, toJson])
  obtain ⟨xs, long, small, same⟩ := sizes.convert (readTexts assignment [text]) _ (by
    rw [← run]
    congr 1 <;> simp [parameters, operands, readField, instruction, field_mkObj, texts_string]
      <;> rfl)
  exact ⟨xs, long, small, by simpa [outputs, instruction, field_mkObj, texts_string] using same⟩

/-- A step that names a byte string, then its encoding. -/
theorem whole_row {length : Nat} {names : List String} {first : StateM LowerState String}
    {state : LowerState} (traced : Traced layout state)
    (below : ∀ text ∈ names, Below state.next text) (keeps : Keeps True layout names first)
    (sized : Sized (first.run state).2 length (first.run state).1) (some_ : 0 < length)
    (fits : length ≤ Noctium.maxBytesLength) :
    Whole ((first >>= encodeFixedBytes length).run state).2 length
      ((first >>= encodeFixedBytes length).run state).1 := by
  obtain ⟨middle, _, held⟩ := keeps.at state traced (.inr trivial) below
  exact whole_encode middle (held _ (List.mem_singleton_self _)) sized some_ fits

private theorem encode_whole (bytes : String) : encodeFixedBytes 32 bytes = (do
    let chunks ← encodeBytes32 bytes
    pure {values := [chunks.1, chunks.2], packed := true}) := by
  simp [encodeFixedBytes]

/-- The digest of any preimage, in two chunks. -/
theorem whole_persistentHash {kind : String} {alignment : List Atom} {operands : List String}
    {state : LowerState} (traced : Traced layout state)
    (below : ∀ text ∈ operands, Below state.next text)
    (same : persistentAlignment layout kind = printed alignment) :
    let step := (lowerPersistentHash kind alignment operands).run state
    Whole step.2 32 {values := step.1, packed := true} := by
  have keeps : Keeps True layout operands (cachedRow ("persistent_hash:" ++ kind, operands, none)
      fun out => instruction "persistent_hash" [("alignment", printed alignment),
        ("inputs", toJson operands), ("output", toJson out)]) :=
    keeps_fixedRow (stem := "persistent_hash") (rest := kind) (by rfl) (by decide) (by decide)
      (fun _ out => by rw [persistentHash_row, same]) (by
        intro out name member
        have shown := mentions_instruction member
        simp [fieldTexts, texts_string, texts_list] at shown
        grind)
  have sized := sized_row traced below keeps
    (single_key (stem := "persistent_hash") (tagged kind "persistent_hash" (by decide)).1
      (by decide)) (length := 32) fun out rest rows row evaluate limit sizes assignment accepted =>
        digest_gives (op := "persistent_hash") (operands := operands) (by simp) (by
          revert row
          read_key "persistent_hash" kind
          exact id) sizes accepted
  have whole := whole_row traced below keeps sized (by decide) (by decide)
  rw [persistentHash_shape]
  rw [funext encode_whole] at whole
  exact whole

/-- The digest of any preimage under one of the other algorithms. -/
theorem whole_alignedDigest {algorithm : Digest} {length : Nat} {alignment : List Atom}
    {operands : List String} {key : Zkir.ExpressionKey} {state : LowerState}
    (traced : Traced layout state) (below : ∀ text ∈ operands, Below state.next text)
    (known : (algorithm.opcode, length) ∈
      [("persistent_hash", 32), ("sha512", 64), ("keccak256", 32)])
    (single : compound key = false ∧ position key = 0)
    (reads : ∀ out rest, keyRow layout key (out :: rest) = instruction algorithm.opcode
      [("alignment", printed alignment), ("inputs", toJson operands), ("output", toJson out)]) :
    Whole ((lowerAlignedDigest algorithm length alignment operands key).run state).2 length
      ((lowerAlignedDigest algorithm length alignment operands key).run state).1 := by
  rw [alignedDigest_shape]
  have keeps : Keeps True layout operands (cachedRow key fun out => instruction algorithm.opcode
      [("alignment", printed alignment), ("inputs", toJson operands), ("output", toJson out)]) :=
    keeps_keyRow single.1 single.2 (fun _ out => reads out []) (by
      intro out name member
      have shown := mentions_instruction member
      simp [fieldTexts, texts_string, texts_list] at shown
      grind)
  have sized := sized_row traced below keeps single (length := length)
    fun out rest rows row evaluate limit sizes assignment accepted =>
      digest_gives known (reads out rest ▸ row) sizes accepted
  refine whole_row traced below keeps sized ?_ ?_ <;>
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at known
      rcases known with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

private theorem whole_bytesDigest {algorithm : Digest} {length width : Nat} {chunks : List String}
    {state : LowerState} (packed : chunks.length = bytesChunkCount length)
    (traced : Traced layout state) (below : ∀ text ∈ chunks.reverse, Below state.next text)
    (known : (algorithm.opcode, width) ∈
      [("persistent_hash", 32), ("sha512", 64), ("keccak256", 32)])
    (member : algorithm.opcode ∈ ["persistent_hash", "sha512", "keccak256"]) :
    let step := (lowerAlignedDigest algorithm width (bytesAlignment length) chunks.reverse
      (algorithm.opcode, chunks.reverse, some length)).run state
    Whole step.2 width step.1 := by
  refine whole_alignedDigest traced below known (digest_single algorithm.opcode member _ _)
    fun out rest => ?_
  have head : keyRow layout (algorithm.opcode, chunks.reverse, some length) (out :: rest) =
      keyRow layout (algorithm.opcode, chunks.reverse, some length) [out] := by
    cases algorithm <;> simp only [Digest.opcode]
    · read_plain_key "persistent_hash"
      rfl
    · read_plain_key "sha512"
      rfl
    · read_plain_key "keccak256"
      rfl
  rw [head, digest_row layout out _ algorithm.opcode member,
    digestAlignment_bytes _ _ _ (by simpa using packed)]

theorem whole_fixedByteHash {algorithm : Digest} {length width : Nat} {value : ByteOperands}
    {state : LowerState} (traced : Traced layout state)
    (below : ∀ text ∈ value.values, Below state.next text)
    (known : (algorithm.opcode, width) ∈
      [("persistent_hash", 32), ("sha512", 64), ("keccak256", 32)]) :
    Whole ((lowerFixedByteHash algorithm length width value).run state).2 width
      ((lowerFixedByteHash algorithm length width value).run state).1 := by
  obtain ⟨middle, _, held⟩ := (keeps_byteChunks (layout := layout) (clean := True)
    length value).at state traced (.inr trivial) below
  have held : ∀ text ∈ ((byteChunks length value).run state).1.reverse,
      Below ((byteChunks length value).run state).2.next text := fun text member =>
    held text (List.mem_reverse.mp member)
  have member := digest_known algorithm
  rcases byteChunks_count length value state with rejected | packed
  · refine .inl (.inl (rejected.grows ?_))
    exact ((keeps_alignedDigest (layout := layout) (clean := False) algorithm width _ _ _
      (digest_single algorithm.opcode member _ _) fun never => never.elim).at _ middle (.inl rejected)
        held).2.1
  · exact whole_bytesDigest packed middle held known member

/-- A foreign value converted to bytes has no bound here. -/
theorem loose_foreign (kind : Foreign.Kind) {text : String} {state : LowerState}
    (traced : Traced layout state) (below : Below state.next text) :
    Loose ((lowerForeignToBytes kind text).run state).2 := by
  let key : Zkir.ExpressionKey := ("foreign_to_bytes:" ++ kind.nativeName, [text], none)
  let row := fun (out : String) =>
    instruction "to_bytes" [("input", toJson text), ("output", toJson out)]
  have keeps : Keeps True layout [text] (cachedRow key row) := by keep
  obtain ⟨middle, _, held⟩ := keeps.at state traced (.inr trivial) (by simpa using below)
  have member : (key, ((cachedRow key row).run state).1) ∈
      ((cachedRow key row).run state).2.expressions := by
    cases hit : state.expressions.lookup key with
    | some out =>
      rw [cachedRow_hit hit]
      exact ScalarValidationMeaning.lookup_member hit
    | none =>
      rw [cachedRow_miss hit]
      exact List.mem_cons_self ..
  have loose : Loose ((cachedRow key row).run state).2 :=
    .inr ⟨_, member, by simp [convertsForeign, key]⟩
  rw [foreignToBytes_shape]
  exact loose.grows ((keeps_encodeFixedBytes (layout := layout) (clean := True) kind.byteLength
    _).at _ middle (.inr trivial) held).2.1

/-- A value converted to 32 bytes, in two chunks. -/
theorem whole_toBytes32 {text : String} {state : LowerState} (traced : Traced layout state)
    (below : Below state.next text) :
    let step := (lowerToBytes32 text).run state
    Whole step.2 32 {values := [step.1.1, step.1.2], packed := true} := by
  have whole := whole_row traced (names := [text]) (by simpa using below) (keeps_toBytes text)
    (sized_toBytes traced below) (by decide) (by decide)
  rw [funext encode_whole] at whole
  exact whole

end Rows

section Gives

/-- The operation ends with a byte string of `length` bytes. -/
def Gives (layout : String → Json) (names : List String) (length : Nat)
    (operation : StateM LowerState ByteOperands) : Prop :=
  ∀ state, Traced layout state → (∀ text ∈ names, Below state.next text) →
    Whole (operation.run state).2 length (operation.run state).1

variable {names : List String} {length : Nat}

theorem Gives.fewer {needed : List String} {operation : StateM LowerState ByteOperands}
    (gives : Gives layout needed length operation) (subset : ∀ text ∈ needed, text ∈ names) :
    Gives layout names length operation := fun state traced below =>
  gives state traced fun text member => below text (subset text member)

theorem Gives.known [Texts α] {first : StateM LowerState α}
    {next : α → StateM LowerState ByteOperands} {fact : α → Prop}
    (head : Keeps True layout names first) (holds : ∀ state, fact (first.run state).1)
    (tail : ∀ value, fact value → Gives layout (Texts.texts value ++ names) length (next value)) :
    Gives layout names length (first >>= next) := fun state traced below => by
  obtain ⟨middle, grows, held⟩ := head.at state traced (.inr trivial) below
  exact tail _ (holds state) _ middle fun text member => (List.mem_append.mp member).elim
    (held text) fun old => (below text old).mono grows.next

theorem Gives.bind [Texts α] {first : StateM LowerState α}
    {next : α → StateM LowerState ByteOperands} (head : Keeps True layout names first)
    (tail : ∀ value, Gives layout (Texts.texts value ++ names) length (next value)) :
    Gives layout names length (first >>= next) :=
  Gives.known (fact := fun _ => True) head (fun _ => trivial) fun value _ => tail value

/-- After a rejection any later step gives what is asked of it. -/
theorem Gives.rejected {message : String} {next : Unit → StateM LowerState ByteOperands}
    (tail : Keeps False layout names (next ())) :
    Gives layout names length (rejectLowering message >>= next) := fun state traced below => by
  have refused := rejects message state
  obtain ⟨middle, grows, _⟩ := (keeps_reject (clean := True) (inputs := names) message).at state
    traced (.inr trivial) below
  exact .inl (.inl (refused.grows (tail.at _ middle (.inl refused) fun text member =>
    (below text member).mono grows.next).2.1))

theorem gives_persistentHash {kind : String} {alignment : List Atom} {operands : List String}
    (same : persistentAlignment layout kind = printed alignment) :
    Gives layout operands 32 (do
      return {values := ← lowerPersistentHash kind alignment operands, packed := true}) :=
  fun _ traced below => whole_persistentHash traced below same

theorem gives_sha512Fab {fingerprint : String} {alignment : List Atom} {operands : List String}
    (same : layout ("fab:" ++ fingerprint) = printed alignment) :
    Gives layout operands 64 (lowerAlignedDigest .sha512 64 alignment operands
      ("sha512_fab:" ++ fingerprint, operands, none)) := fun _ traced below =>
  whole_alignedDigest traced below (by simp [Digest.opcode]) (by tagged_key "sha512_fab" fingerprint)
    fun out rest => by
      read_key "sha512_fab" fingerprint
      rw [same]
      rfl

theorem gives_keccak256Fab {fingerprint : String} {alignment : List Atom} {operands : List String}
    (same : layout ("fab:" ++ fingerprint) = printed alignment) :
    Gives layout operands 32 (lowerAlignedDigest .keccak256 32 alignment operands
      ("keccak256_fab:" ++ fingerprint, operands, none)) := fun _ traced below =>
  whole_alignedDigest traced below (by simp [Digest.opcode]) (by tagged_key "keccak256_fab" fingerprint)
    fun out rest => by
      read_key "keccak256_fab" fingerprint
      rw [same]
      rfl

theorem gives_pointDigest {operands : List String} (five : operands.length = 5) :
    Gives layout operands 32 (lowerAlignedDigest .keccak256 32 pointAlignment operands
      ("keccak256", operands, some 96)) := fun _ traced below => by
  refine whole_alignedDigest traced below (by simp [Digest.opcode]) (digest_single "keccak256" (by decide) _ _)
    fun out rest => ?_
  have head : keyRow layout ("keccak256", operands, some 96) (out :: rest) =
      keyRow layout ("keccak256", operands, some 96) [out] := by
    read_plain_key "keccak256"
    rfl
  rw [head, digest_row layout out _ "keccak256" (by decide), digestAlignment_point _ five]
  rfl

end Gives

section Selects

/-- Each chunk of a byte string is below its bound. -/
theorem known_chunk {length : Nat} {values : List String} {state : LowerState}
    (sizes : Sizes evaluate limit) (whole : Whole state length {values, packed := true})
    {index : Nat} (inside : index < values.length) :
    Known evaluate state [values[index]] fun found =>
      ∃ x, x < 256 ^ bytesChunkWidth length index ∧ found = [.native x] := by
  rcases whole with loose | whole
  · exact .inl loose
  rcases (whole evaluate limit sizes).2 with loose | reads
  · exact .inl loose
  refine .inr fun assignment accepted => ?_
  obtain ⟨_, ⟨xs, rfl, small, rfl⟩, read⟩ := reads assignment accepted
  have long : (chunkValues xs).length = values.length := reads_length read
  have width : index < (chunkValues xs).length := by omega
  have here := reads_take 1 (reads_drop index read)
  have single : ∀ {α : Type} (items : List α) (fits : index < items.length),
      (items.drop index).take 1 = [items[index]] := fun items fits => by
    rw [List.drop_eq_getElem_cons fits]
    rfl
  rw [show held true xs = chunkValues xs from rfl, single _ inside, single _ width] at here
  obtain ⟨x, low, same⟩ := chunkValues_small small width
  exact ⟨_, ⟨x, low, rfl⟩, by rw [here, same]⟩

/-- A choice between two byte strings, chunk by chunk. -/
theorem whole_selects {bit : String} {length : Nat} {yes no : List String} {state : LowerState}
    (traced : Traced layout state) (chosen : Below state.next bit)
    (below : ∀ text ∈ yes ++ no, Below state.next text)
    (first : Whole state length {values := yes, packed := true})
    (second : Whole state length {values := no, packed := true}) :
    let step := ((yes.zip no).mapM fun pair => selectOperands bit pair.1 pair.2).run state
    Whole step.2 length {values := step.1, packed := true} := by
  have pairs : ∀ pair ∈ yes.zip no, Below state.next pair.1 ∧ Below state.next pair.2 :=
    fun pair member => have parts := List.of_mem_zip (a := pair.1) (b := pair.2) member
      ⟨below _ (List.mem_append_left _ parts.1), below _ (List.mem_append_right _ parts.2)⟩
  have grows := ((keeps_selectChunks (layout := layout) (clean := True) bit yes no).at state traced
    (.inr trivial) (by simpa [chosen] using below)).2.1
  have known := fun evaluate limit (sizes : Sizes evaluate limit) =>
    known_selects (bit := bit) sizes (pairs := yes.zip no) (kind := fun index found =>
      ∃ x, x < 256 ^ bytesChunkWidth length index ∧ found = [.native x]) traced chosen pairs
      fun index inside => by
        have both : index < yes.length ∧ index < no.length := by
          simpa [Nat.lt_min] using inside
        simp only [List.getElem_zip]
        exact ⟨known_chunk sizes first both.1, known_chunk sizes second both.2⟩
  intro step
  by_cases loose : Loose step.2
  · exact .inl loose
  refine .inr fun evaluate limit sizes => ?_
  have counts : yes.length = bytesChunkCount length ∧ no.length = bytesChunkCount length := by
    have left := (first.resolve_left fun early => loose (early.grows grows)) evaluate limit sizes
    have right := (second.resolve_left fun early => loose (early.grows grows)) evaluate limit sizes
    exact ⟨by simpa [Counted] using left.1, by simpa [Counted] using right.1⟩
  have count : step.1.length = bytesChunkCount length :=
    (known evaluate limit sizes).1.trans (by simp [counts.1, counts.2])
  exact (whole_chunks count fun index inside evaluate limit sizes =>
    (known evaluate limit sizes).2 index inside).resolve_left loose evaluate limit sizes

end Selects

end Steps

end Noctium.Verification.ReuseChunks
