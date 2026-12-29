import Noctium.Verification.ReuseSplice

/-! Packing reuse and byte leaf reuse in a whole program. Each reuse is put
back to the native rows it stands for, inside the artifact an ordinary build
ships. -/
namespace Noctium.Verification.ReuseWhole

open Lean Noctium.Backend Zkir ReuseSemantics ReuseCache ReuseTrace ReuseReroute ReuseCompiled
  ReuseRuns ReusePacking ReuseLeaves ReuseShipped ReuseSplice

open Noctium.Backend.Zkir.Internal (packBytes byteChunks lowerFixedSlice lowerFixedConcat lowerFixedByteAt
  lowerReversedBytes32ByteAt lowerFixedReverse)

/-- What a byte operand of `length` bytes reads: leaves below 256, or the chunks
that hold them. -/
def Bytes (packed : _root_.Bool) (length : Nat) (values : List Value) : Prop :=
  ∃ xs : List Nat, xs.length = length ∧ (∀ x ∈ xs, x < 256) ∧ values = held packed xs

theorem Bytes.some (packed : _root_.Bool) (length : Nat) : ∃ values, Bytes packed length values :=
  ⟨_, List.replicate length 0, by simp, fun x member => by
    rw [(List.mem_replicate.mp member).2]; decide, rfl⟩

/-- Two operands next to each other. -/
def Both (left right : List Value → Prop) (values : List Value) : Prop :=
  ∃ first second, left first ∧ right second ∧ values = first ++ second

/-- Packing without the zero rules: one multiplication and one addition for
every byte, literal zeros included. -/
def packEvery : List String → StateM LowerState String
  | [] => pure "0x00"
  | byte :: rest => do binary "add" byte (← binary "mul" (fieldImmediate 256) (← packEvery rest))

/-- Read every byte of an operand through a native `nth`. -/
def everyByte (length : Nat) (operation : StateM LowerState ByteOperands) :
    StateM LowerState (List String) := do
  let value ← operation
  (List.range length).mapM fun index => nativeByteAt length index value

section Rules

variable {evaluate : Evaluator} {limit : Nat} {layout : String → Json}

theorem runs_packEvery (rules : Arithmetic evaluate) : ∀ (bytes : List String) (xs : List Nat),
    bytes.length = xs.length → (∀ x ∈ xs, x < 256) →
    Runs evaluate layout bytes (xs.map .native) (packEvery bytes)
      [.native (Native.littleEndian xs % Field.modulus)] fun _ => True
  | [], [], _, _ => by
    refine Runs.pure trivial (fun text member => .inr fun next => ?_) fun assignment given => ?_
    · rw [List.mem_singleton.mp member]
      exact Below.zero next
    · simp [Texts.texts, read_single, read_zero, Native.littleEndian]
  | byte :: rest, x :: xs, length, small => by
    have low : x < 256 := small x (by simp)
    have reduced : ∀ number, number % Field.modulus < Field.modulus :=
      fun number => Nat.mod_lt _ (by decide)
    unfold packEvery
    refine Runs.bind ((runs_packEvery rules rest xs (by simpa using length)
      fun x member => small x (List.mem_cons_of_mem _ member)).focus
        (fun _ member => .inl (List.mem_cons_of_mem _ member)) fun assignment given => ?_)
      fun suffix _ => ?_
    · obtain ⟨_, _, same, _, held⟩ := reads_cons.mp given
      cases same
      exact held
    refine Runs.bind ((runs_binary rules (left := fieldImmediate 256) (right := suffix) (x := 256)
      (by decide) (reduced (Native.littleEndian xs))).2.focus ?_ fun assignment given => ?_)
      fun scaled _ => ?_
    · intro text member
      rcases List.mem_cons.mp member with rfl | other
      · exact .inr fun next => Below.immediate next 256
      · exact .inl (List.mem_append_left _ other)
    · obtain ⟨_, _, same, first, _⟩ := reads_cons.mp given
      cases same
      exact reads_cons.mpr ⟨_, _, rfl, read_immediate assignment (by decide), reads_one.mpr first⟩
    refine ((runs_binary rules (left := byte) (right := scaled)
      (Nat.lt_trans low (by decide : 256 < Field.modulus))
      (reduced (256 * (Native.littleEndian xs % Field.modulus)))).1.focus ?_
      fun assignment given => ?_).restate fun _ _ => ?_
    · intro text member
      rcases List.mem_cons.mp member with rfl | other
      · exact .inl (by simp)
      · rw [List.mem_singleton.mp other]
        exact .inl (by simp [Texts.texts])
    · obtain ⟨_, _, same, first, others⟩ := reads_cons.mp given
      cases same
      obtain ⟨_, _, same, _, others⟩ := reads_cons.mp others
      cases same
      obtain ⟨_, _, same, second, _⟩ := reads_cons.mp others
      cases same
      exact reads_cons.mpr ⟨_, _, rfl, second, reads_one.mpr first⟩
    · simp [Native.littleEndian, Nat.add_mod, Nat.mul_mod]

/-- Skipping literal zeros and scaling once over a run of them gives the field
that packing every byte gives. -/
theorem packing_equivalent (rules : Arithmetic evaluate) (bytes : List String)
    (fits : bytes.length ≤ 31) :
    Equivalent evaluate layout (Bytes false bytes.length) bytes (packBytes bytes)
      (packEvery bytes) := by
  rintro _ ⟨xs, length, small, rfl⟩
  refine ⟨_, _, _, runs_packBytes rules length.symm small (by omega),
    (runs_packEvery rules bytes xs length.symm small).restate fun _ _ => ?_⟩
  have bound : Native.littleEndian xs < Field.modulus :=
    Nat.lt_of_lt_of_le (ScalarTermMeaning.littleEndian_lt_pow_of_bytes xs small)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : xs.length ≤ 31)) (by decide))
  rw [Nat.mod_eq_of_lt bound]

theorem runs_everyByte (rules : ByteRows evaluate limit) {names : List String}
    {values : List Value} {operation : StateM LowerState ByteOperands} {ys : List Nat}
    (carries : Carries evaluate layout names values operation ys) (fits : ys.length ≤ limit)
    (small : ∀ y ∈ ys, y < 256) :
    Runs evaluate layout names values (everyByte ys.length operation) (ys.map .native)
      fun found => found.length = ys.length := by
  obtain ⟨packed, runs⟩ := carries
  refine runs.chain fun value facts => ⟨value.values, held packed ys, fun _ member => .inl member,
    fun _ left _ => left, ?_⟩
  have each := Runs.each (evaluate := evaluate) (layout := layout) (names := value.values)
    (values := held packed ys) (items := List.range ys.length)
    (step := fun index => nativeByteAt ys.length index value)
    (result := fun index => .native ys[index]!) fun index member => by
      have inside := List.mem_range.mp member
      have read := (runs_fixedByteAt (layout := layout) rules facts.2 inside fits small).2
      rwa [facts.1, ← getElem!_pos ys index inside] at read
  have listed : (List.range ys.length).map (fun index => (.native ys[index]! : Value)) =
      ys.map .native := by
    refine List.ext_getElem (by simp) fun index left right => ?_
    have inside : index < ys.length := by simpa using right
    simp only [List.getElem_map, List.getElem_range, getElem!_pos ys index inside]
  rw [listed] at each
  simpa using each

/-- A slice of leaves takes the leaves in range. Slicing natively and reading
every byte of the result gives the same bytes. -/
theorem slice_equivalent (rules : ByteRows evaluate limit) {value : ByteOperands}
    {length start stop : Nat} (leaves : value.packed = false) (counted : Counted value length)
    (ordered : start < stop) (inside : stop ≤ length) (fits : length ≤ limit) :
    Equivalent evaluate layout (Bytes false length) value.values
      (lowerFixedSlice length start stop value)
      (everyByte (stop - start) (nativeSlice length start stop value)) := by
  rintro _ ⟨xs, rfl, small, rfl⟩
  have width := sliced_length (Nat.le_of_lt ordered) inside
  have native := runs_everyByte (layout := layout) rules
    (carries_nativeSlice rules counted ordered inside fits small)
    (by rw [width]; omega) (sliced_small small)
  rw [width, leaves] at native
  refine ⟨_, fun _ => True, _, ?_, native⟩
  rw [leaf_slice leaves counted ordered inside]
  refine Runs.pure trivial (fun _ member =>
    .inl (List.mem_of_mem_drop (List.mem_of_mem_take member))) fun assignment given => ?_
  rw [List.map_take, List.map_drop]
  exact reads_take _ (reads_drop _ given)

/-- Joining leaves lists them in order. -/
theorem concat_equivalent (rules : ByteRows evaluate limit) {left right : ByteOperands}
    {first second : Nat} (leftLeaves : left.packed = false) (rightLeaves : right.packed = false)
    (leftCounted : Counted left first) (rightCounted : Counted right second)
    (some_ : 0 < first) (more : 0 < second) (fits : first + second ≤ limit) :
    Equivalent evaluate layout (Both (Bytes false first) (Bytes false second))
      (left.values ++ right.values) (lowerFixedConcat first second left right)
      (everyByte (first + second) (nativeConcat first second left right)) := by
  rintro _ ⟨_, _, ⟨xs, rfl, low, rfl⟩, ⟨ys, rfl, high, rfl⟩, rfl⟩
  have small : ∀ x ∈ xs ++ ys, x < 256 := fun x member =>
    (List.mem_append.mp member).elim (low x) (high x)
  have native := runs_everyByte (layout := layout) rules
    (carries_nativeConcat rules leftCounted rightCounted some_ more fits small)
    (by simpa using fits) small
  rw [List.length_append, leftLeaves, rightLeaves] at native
  refine ⟨_, fun _ => True, _, ?_, native⟩
  have leftWidth : left.values.length = xs.length := by
    simpa [Counted, leftLeaves] using leftCounted
  have rightWidth : right.values.length = ys.length := by
    simpa [Counted, rightLeaves] using rightCounted
  have shape : lowerFixedConcat xs.length ys.length left right =
      pure {values := left.values ++ right.values} := by
    have one : xs.length ≠ 0 := by omega
    have two : ys.length ≠ 0 := by omega
    simp [lowerFixedConcat, one, two, leftLeaves, rightLeaves, leftWidth, rightWidth]
  rw [shape]
  refine Runs.pure trivial (fun _ member => .inl member) fun assignment given => ?_
  show readTexts assignment (left.values ++ right.values) = _
  simpa [held] using given

/-- Joining any two operands gives the chunks of the native concatenation. This
covers a prefix that ends on a chunk boundary and keeps its chunks. -/
theorem join_equivalent (rules : ByteRows evaluate limit) {left right : ByteOperands}
    {first second : Nat} (leftCounted : Counted left first) (rightCounted : Counted right second)
    (some_ : 0 < first) (more : 0 < second) (fits : first + second ≤ limit) :
    Equivalent evaluate layout (Both (Bytes left.packed first) (Bytes right.packed second))
      (left.values ++ right.values)
      (lowerFixedConcat first second left right >>= byteChunks (first + second))
      (nativeConcat first second left right >>= byteChunks (first + second)) := by
  rintro _ ⟨_, _, ⟨xs, rfl, low, rfl⟩, ⟨ys, rfl, high, rfl⟩, rfl⟩
  have small : ∀ x ∈ xs ++ ys, x < 256 := fun x member =>
    (List.mem_append.mp member).elim (low x) (high x)
  have one := (carries_concat (layout := layout) rules leftCounted rightCounted fits
    small).chunks rules.toArithmetic small
  have two := (carries_nativeConcat (layout := layout) rules leftCounted rightCounted some_ more
    fits small).chunks rules.toArithmetic small
  rw [List.length_append] at one two
  exact ⟨_, _, _, one, two⟩

/-- A byte of any operand is the byte a native `nth` reads. -/
theorem byteAt_equivalent (rules : ByteRows evaluate limit) {value : ByteOperands}
    {length index : Nat} (counted : Counted value length) (inside : index < length)
    (fits : length ≤ limit) :
    Equivalent evaluate layout (Bytes value.packed length) value.values
      (lowerFixedByteAt length index value) (nativeByteAt length index value) := by
  rintro _ ⟨xs, rfl, small, rfl⟩
  have runs := runs_fixedByteAt (layout := layout) rules counted inside fits small
  exact ⟨_, _, _, runs.1, runs.2⟩

/-- A byte of a reversed Bytes32 is the mirrored byte. The native path reverses
first. -/
theorem reversedByte_equivalent (rules : ByteRows evaluate limit) {value : ByteOperands}
    {index : Nat} (counted : Counted value 32) (inside : index < 32) (fits : 32 ≤ limit) :
    Equivalent evaluate layout (Bytes value.packed 32) value.values
      (lowerReversedBytes32ByteAt index value)
      (lowerFixedReverse 32 value >>= lowerFixedByteAt 32 index) := by
  rintro _ ⟨xs, width, small, rfl⟩
  have runs := runs_reversedByte (layout := layout) rules (width ▸ counted) width inside fits small
  exact ⟨_, _, _, runs.1, runs.2⟩

/-- A value below 256 is the low byte of its Bytes32 encoding, and the other
bytes are zero. -/
theorem widened_equivalent (rules : ByteRows evaluate limit) (byte : String) (fits : 32 ≤ limit) :
    Equivalent evaluate layout (Bytes false 1) [byte]
      (pure (widenedLeaves byte) : StateM LowerState ByteOperands)
      (everyByte 32 (nativeToBytes32 byte)) := by
  rintro _ ⟨xs, single, small, rfl⟩
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp single
  have native := runs_everyByte (layout := layout) rules
    (carries_nativeToBytes32 rules byte (small x (by simp)) fits) (by simpa using fits)
    (widened_small (small x (by simp)))
  exact ⟨_, _, _, runs_widenedLeaves byte x, by simpa [held] using native⟩

end Rules

end Noctium.Verification.ReuseWhole
