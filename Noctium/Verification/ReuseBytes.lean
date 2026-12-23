import Noctium.Verification.ReuseHelpers

/-! Byte, foreign-field and point helpers keep the cache trace. -/
namespace Noctium.Verification.ReuseHelpers

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseTactic

open_lowering rejectLowering lowerPointCoordinates lowerPointFromCoordinatesFresh
  lowerPointFromCoordinatesFinish lowerPointFromCoordinates lowerForeignConstant
  assertEqual assertForeignNonzero lowerForeignUnary lowerForeignBinary encodeByte
  lowerToBytes32Bytes lowerToBytes32 bytes32Chunks lowerBytesFromChunks byteChunks
  lowerFixedBytesFromChunks encodeFixedBytes lowerForeignToBytes lowerForeignFromBytes
  lowerFixedReverse lowerFixedSlice lowerFixedConcat lowerByteAtFromBytes lowerFixedByteAt
  lowerRawFixedByteAt lowerReversedBytes32ByteAt nativeTypeName lowerFromBytes32 lowerFromBytes

variable {layout : String → Json} {inputs : List String} {clean : Prop}

/-- One cached row whose operation name has no tag. -/
theorem keeps_plainRow {name stem : String} {operands : List String} {number : Option Nat}
    {row : String → Json} (named : family name = stem)
    (ordinary : stem ∉ ["native_to_bool", "typed_bool", "from_coordinates_jubjub",
      "poseidon_permutation_v1",
      "encode_foreign", "encode_bytes32", "encode_bytes"])
    (reads : clean → ∀ out, keyRow layout (name, operands, number) [out] = row out)
    (names : ∀ out, ∀ text ∈ mentions (row out),
      text = out ∨ text ∈ inputs ∨ ∀ next, Below next text)
    (real : ∀ out, row out ≠ Json.null := by exact fun _ => instruction_real _ _) :
    Keeps clean layout inputs (cachedRow (name, operands, number) row) :=
  have single := single_key (key := (name, operands, number)) named ordinary
  keeps_keyRow single.1 single.2 reads names real

/-- Names of a row whose inputs are one list. -/
macro "list_names" : tactic => `(tactic| (
  intro out name member
  have shown := mentions_instruction member
  simp [fieldTexts, texts_string, texts_list] at shown
  grind))

@[keep_rule] theorem keeps_foreignToBytesRow (kind : Foreign.Kind) (value : String) :
    Keeps clean layout [value] (cachedRow ("foreign_to_bytes:" ++ kind.nativeName, [value], none)
      fun out => instruction "to_bytes" [("input", toJson value), ("output", toJson out)]) :=
  keeps_fixedRow (stem := "foreign_to_bytes") (rest := kind.nativeName) (by rfl) (by decide)
    (by decide) (fun _ out => foreignToBytes_row layout value out _) (by row_names)

@[keep_rule] theorem keeps_foreignFromBytesRow (kind : Foreign.Kind) (length : Nat)
    (bytes : String) :
    Keeps clean layout [bytes] (cachedRow
      ("foreign_from_bytes:" ++ kind.nativeName, [bytes], some length) fun out =>
        instruction "from_bytes" [("bytes", toJson bytes), ("type", toJson kind.nativeName),
          ("output", toJson out)]) :=
  keeps_fixedRow (stem := "foreign_from_bytes") (rest := kind.nativeName) (by rfl) (by decide)
    (by decide) (fun _ out => foreignFromBytes_row layout bytes out _ _) (by row_names)

@[keep_rule] theorem keeps_fromBytesRow (type bytes : String) :
    Keeps clean layout [bytes] (cachedRow ("from_bytes:" ++ type, [bytes], none) fun out =>
      instruction "from_bytes" [("bytes", toJson bytes), ("type", toJson type),
        ("output", toJson out)]) :=
  keeps_fixedRow (stem := "from_bytes") (rest := type) (by rfl) (by decide)
    (by decide) (fun _ out => fromBytes_row layout bytes out _) (by row_names)

@[keep_rule] theorem keeps_reverseRow (bytes : String) :
    Keeps clean layout [bytes] (cachedRow ("reverse", [bytes], none) fun out =>
      instruction "reverse" [("bytes", toJson bytes), ("output", toJson out)]) :=
  keeps_plainRow (stem := "reverse") (by decide) (by decide)
    (fun _ out => reverse_row layout bytes out) (by row_names)

@[keep_rule] theorem keeps_nthRow (bytes : String) (index : Nat) :
    Keeps clean layout [bytes] (cachedRow ("nth", [bytes], some index) fun out =>
      instruction "nth" [("bytes", toJson bytes), ("index", toJson index),
        ("output", toJson out)]) :=
  keeps_plainRow (stem := "nth") (by decide) (by decide)
    (fun _ out => nth_row layout bytes out index) (by row_names)

@[keep_rule] theorem keeps_sliceRow (bytes : String) (start count : Nat) :
    Keeps clean layout [bytes] (cachedRow ("slice:" ++ toString start, [bytes], some count)
      fun out => instruction "slice" [("bytes", toJson bytes), ("start", toJson start),
        ("len", toJson count), ("output", toJson out)]) :=
  keeps_fixedRow (stem := "slice") (rest := toString start) (by rfl) (by decide)
    (by decide) (fun _ out => slice_row layout bytes out start count) (by row_names)

@[keep_rule] theorem keeps_concatRow (left right : String) :
    Keeps clean layout [left, right] (cachedRow ("concat", [left, right], none) fun out =>
      instruction "concat" [("inputs", toJson [left, right]), ("output", toJson out)]) :=
  keeps_plainRow (stem := "concat") (by decide) (by decide)
    (fun _ out => concat_row layout left right out) (by row_names)

@[keep_rule] theorem keeps_foreignPointRow (curve : Foreign.Curve) (left right : String) :
    Keeps clean layout [left, right] (cachedRow
      ("from_coordinates:" ++ curve.name, [left, right], none) fun out =>
        instruction "from_coordinates" [("inputs", toJson [left, right]),
          ("output", toJson out)]) :=
  keeps_fixedRow (stem := "from_coordinates") (rest := curve.name) (by rfl) (by decide)
    (by decide) (fun _ out => foreignPoint_row layout left right out _) (by row_names)

@[keep_rule] theorem keeps_assertEqual (left right : String) :
    Keeps clean layout [left, right] (assertEqual left right) := by
  unfold assertEqual
  keep

@[keep_rule] theorem keeps_assertForeignNonzero (kind : Foreign.Kind) (value : String) :
    Keeps clean layout [value] (assertForeignNonzero kind value) := by
  unfold assertForeignNonzero
  keep

theorem foreignToBytes_shape (kind : Foreign.Kind) (value : String) :
    lowerForeignToBytes kind value = (do
      let output ← cachedRow ("foreign_to_bytes:" ++ kind.nativeName, [value], none) fun out =>
        instruction "to_bytes" [("input", toJson value), ("output", toJson out)]
      encodeFixedBytes kind.byteLength output) := by
  unfold lowerForeignToBytes
  cached_shape ("foreign_to_bytes:" ++ kind.nativeName, [value], none)

@[keep_rule] theorem keeps_foreignToBytes (kind : Foreign.Kind) (value : String) :
    Keeps clean layout [value] (lowerForeignToBytes kind value) := by
  rw [foreignToBytes_shape]
  keep

/-- The point roundtrip checks follow every decode, outside the cache. -/
theorem keeps_roundtrip (chunks encoded : List String) :
    Keeps clean layout (chunks ++ encoded) (do
      for (original, value) in chunks.zip encoded do assertEqual original value) := by
  refine Keeps.forIn fun item member value => ?_
  have parts := List.of_mem_zip (a := item.1) (b := item.2) member
  refine Keeps.bind ((keeps_assertEqual item.1 item.2).weaken ?_) fun _ => ?_
  · grind
  · keep

theorem byteAt_shape (index : Nat) (bytes : String) :
    lowerByteAtFromBytes index bytes = (do
      let byte ← cachedRow ("nth", [bytes], some index) fun out =>
        instruction "nth" [("bytes", toJson bytes), ("index", toJson index), ("output", toJson out)]
      encodeByte byte) := by
  unfold lowerByteAtFromBytes
  cached_shape ("nth", [bytes], some index)

@[keep_rule] theorem keeps_byteAt (index : Nat) (bytes : String) :
    Keeps clean layout [bytes] (lowerByteAtFromBytes index bytes) := by
  rw [byteAt_shape]
  keep

@[keep_rule] theorem keeps_rawFixedByteAt (length index : Nat) (bytes : String) :
    Keeps clean layout [bytes] (lowerRawFixedByteAt length index bytes) := by
  unfold lowerRawFixedByteAt
  keep

@[keep_rule] theorem keeps_fixedByteAt (length index : Nat) (value : ByteOperands) :
    Keeps clean layout value.values (lowerFixedByteAt length index value) := by
  unfold lowerFixedByteAt
  keep

@[keep_rule] theorem keeps_reversedByteAt (index : Nat) (value : ByteOperands) :
    Keeps clean layout value.values (lowerReversedBytes32ByteAt index value) := by
  unfold lowerReversedBytes32ByteAt
  keep

theorem reverse_shape (length : Nat) (value : ByteOperands) (some : length ≠ 0) :
    lowerFixedReverse length value = (do
      let input ← lowerFixedBytesFromChunks length (← byteChunks length value)
      let output ← cachedRow ("reverse", [input], none) fun out =>
        instruction "reverse" [("bytes", toJson input), ("output", toJson out)]
      encodeFixedBytes length output) := by
  have nonzero : (length == 0) = false := by simpa using some
  simp only [lowerFixedReverse, nonzero]
  refine bind_congr fun chunks => bind_congr fun input => ?_
  cached_shape ("reverse", [input], none)

@[keep_rule] theorem keeps_fixedReverse (length : Nat) (value : ByteOperands) :
    Keeps clean layout value.values (lowerFixedReverse length value) := by
  by_cases empty : length = 0
  · subst empty
    have shape : lowerFixedReverse 0 value = pure {values := []} := rfl
    rw [shape]
    keep
  · rw [reverse_shape length value empty]
    keep

/-- The slice of a packed byte string goes through the typed native operation. -/
theorem slice_shape (length start end_ : Nat) (value : ByteOperands)
    (inside : start < end_ ∧ end_ ≤ length) (packed : value.packed = true) :
    lowerFixedSlice length start end_ value = (do
      let input ← lowerFixedBytesFromChunks length (← byteChunks length value)
      let output ← cachedRow ("slice:" ++ toString start, [input], some (end_ - start)) fun out =>
        instruction "slice" [("bytes", toJson input), ("start", toJson start),
          ("len", toJson (end_ - start)), ("output", toJson out)]
      encodeFixedBytes (end_ - start) output) := by
  have different : (start == end_) = false := by simp; omega
  have before : decide (start ≤ end_) = true := by simp; omega
  have within : decide (end_ ≤ length) = true := by simp; omega
  simp only [lowerFixedSlice, before, within, different, packed]
  refine bind_congr fun chunks => bind_congr fun input => ?_
  cached_shape ("slice:" ++ toString start, [input], some (end_ - start))

@[keep_rule] theorem keeps_fixedSlice (length start end_ : Nat) (value : ByteOperands) :
    Keeps clean layout value.values (lowerFixedSlice length start end_ value) := by
  by_cases inside : start < end_ ∧ end_ ≤ length
  · cases packed : value.packed with
    | true =>
      rw [slice_shape length start end_ value inside packed]
      keep
    | false =>
      have different : (start == end_) = false := by simp; omega
      have before : decide (start ≤ end_) = true := by simp; omega
      have within : decide (end_ ≤ length) = true := by simp; omega
      simp only [lowerFixedSlice, before, within, different, packed, Bool.and_self, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
      keep
  · unfold lowerFixedSlice
    split
    · keep
    · next bounds =>
      split
      · keep
      · next different =>
        simp at bounds different
        omega

/-- The unaligned join of two packed byte strings. -/
theorem concat_shape (leftLength rightLength : Nat) (left right : ByteOperands)
    (leftSome : leftLength ≠ 0) (rightSome : rightLength ≠ 0)
    (packed : left.packed = true ∨ right.packed = true) (unaligned : leftLength % 31 ≠ 0) :
    lowerFixedConcat leftLength rightLength left right = (do
      let first ← lowerFixedBytesFromChunks leftLength (← byteChunks leftLength left)
      let second ← lowerFixedBytesFromChunks rightLength (← byteChunks rightLength right)
      let output ← cachedRow ("concat", [first, second], none) fun out =>
        instruction "concat" [("inputs", toJson [first, second]), ("output", toJson out)]
      encodeFixedBytes (leftLength + rightLength) output) := by
  have first : (leftLength == 0) = false := by simpa using leftSome
  have second : (rightLength == 0) = false := by simpa using rightSome
  have third : (leftLength % 31 == 0) = false := by simpa using unaligned
  have fourth : (!left.packed && !right.packed) = false := by
    rcases packed with same | same <;> simp [same]
  simp only [lowerFixedConcat, first, second, third, fourth]
  refine bind_congr fun _ => bind_congr fun first => bind_congr fun _ => bind_congr fun second => ?_
  cached_shape ("concat", [first, second], none)

@[keep_rule] theorem keeps_fixedConcat (leftLength rightLength : Nat) (left right : ByteOperands) :
    Keeps clean layout (left.values ++ right.values)
      (lowerFixedConcat leftLength rightLength left right) := by
  by_cases general : leftLength ≠ 0 ∧ rightLength ≠ 0 ∧
      (left.packed = true ∨ right.packed = true) ∧ leftLength % 31 ≠ 0
  · rw [concat_shape _ _ _ _ general.1 general.2.1 general.2.2.1 general.2.2.2]
    keep
  · unfold lowerFixedConcat
    split
    · keep
    split
    · keep
    split
    · keep
    split
    · keep
    · next h₁ h₂ h₃ h₄ =>
      simp at h₁ h₂ h₃ h₄
      exact absurd ⟨h₁, h₂, by grind, h₄⟩ general

theorem keeps_pointFinish (left right point : String) :
    Keeps clean layout [left, right, point] (do
      let (x, y) ← lowerPointCoordinates point
      assertEqual left x
      assertEqual right y
      pure point) := by
  keep

theorem foreignPoint_shape (curve : Foreign.Curve) (left right : String) :
    lowerForeignBinary (.fromCoordinates curve) left right = (do
      let output ← cachedRow ("from_coordinates:" ++ curve.name, [left, right], none) fun out =>
        instruction "from_coordinates" [("inputs", toJson [left, right]), ("output", toJson out)]
      let (x, y) ← lowerPointCoordinates output
      assertEqual left x
      assertEqual right y
      pure output) := by
  simp only [lowerForeignBinary]
  cached_shape ("from_coordinates:" ++ curve.name, [left, right], none)

@[keep_rule] theorem keeps_foreignBinary (op : Foreign.BinaryOp) (left right : String) :
    Keeps clean layout [left, right] (lowerForeignBinary op left right) := by
  cases op with
  | add => simp only [lowerForeignBinary]; keep
  | sub => simp only [lowerForeignBinary]; keep
  | mul => simp only [lowerForeignBinary]; keep
  | ecMul curve =>
    rw [foreignMul_shape]
    exact keeps_fixedRow (stem := "ec_mul") (rest := curve.name) (by rfl) (by decide)
      (by decide) (fun _ out => foreignMul_row layout left right out _) (by row_names)
  | fromCoordinates curve =>
    rw [foreignPoint_shape]
    keep

@[keep_rule] theorem keeps_foreignUnary (op : Foreign.UnaryOp) (value : String) :
    Keeps clean layout [value] (lowerForeignUnary op value) := by
  cases op with
  | neg => simp only [lowerForeignUnary]; keep
  | inv => simp only [lowerForeignUnary]; keep
  | x curve | y curve =>
    simp only [lowerForeignUnary]
    generalize Noctium.Backend.Native.coordinateExtractionRequiresNonidentity curve = needed
    cases needed <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> keep
  | mulGenerator curve =>
    rw [foreignGenerator_shape]
    exact keeps_fixedRow (stem := "ec_mul_generator") (rest := curve.name) (by rfl) (by decide)
      (by decide) (fun _ out => foreignGenerator_row layout value out _) (by row_names)

/-- The part of a Bytes32 decode after the source is one native byte string. -/
theorem fromBytes32_shape (target : Ty) (values : List String) :
    lowerFromBytes32 target values = (do
      let (low31, highByte) ← bytes32Chunks values
      let bytes ← lowerBytesFromChunks low31 highByte
      let output ← cachedRow ("from_bytes:" ++ nativeTypeName target, [bytes], none) fun out =>
        instruction "from_bytes" [("bytes", toJson bytes),
          ("type", toJson (nativeTypeName target)), ("output", toJson out)]
      if target == .jubjubPoint then do
        let (roundtripLow, roundtripHigh) ← lowerToBytes32 output
        let highEq ← binary "test_eq" highByte roundtripHigh
        emit "assert" [("cond", toJson highEq)]
        let lowEq ← binary "test_eq" low31 roundtripLow
        emit "assert" [("cond", toJson lowEq)]
      pure output) := by
  unfold lowerFromBytes32
  refine bind_congr fun chunks => bind_congr fun bytes => ?_
  cached_shape ("from_bytes:" ++ nativeTypeName target, [bytes], none)

theorem keeps_fromBytes32 (target : Ty) (values : List String) :
    Keeps clean layout values (lowerFromBytes32 target values) := by
  rw [fromBytes32_shape]
  keep

theorem fromBytesRow_shape (type : String) (length : Nat) (chunks : List String) : (do
      let bytes ← lowerFixedBytesFromChunks length chunks
      let key : Zkir.ExpressionKey := ("from_bytes:" ++ type, [bytes], none)
      match (← get).expressions.lookup key with
      | some existing => pure existing
      | none => do
        let output ← fresh
        emit "from_bytes" [("bytes", toJson bytes), ("type", toJson type),
          ("output", toJson output)]
        modify fun state => {state with expressions := (key, output) :: state.expressions}
        pure output : StateM LowerState String) = (do
      let bytes ← lowerFixedBytesFromChunks length chunks
      cachedRow ("from_bytes:" ++ type, [bytes], none) fun out => instruction "from_bytes"
        [("bytes", toJson bytes), ("type", toJson type), ("output", toJson out)]) := by
  refine bind_congr fun bytes => ?_
  cached_shape ("from_bytes:" ++ type, [bytes], none)

theorem keeps_fromBytes (target : Ty) (length : Nat) (value : ByteOperands) :
    Keeps clean layout value.values (lowerFromBytes target length value) := by
  unfold lowerFromBytes
  refine Keeps.bind (by keep) fun chunks => ?_
  split
  · keep
  · split
    · exact (fromBytesRow_shape _ length chunks) ▸ (by keep)
    · exact (fromBytesRow_shape _ length chunks) ▸ (by keep)
    · keep

theorem foreignFromBytes_shape (kind : Foreign.Kind) (length : Nat) (value : ByteOperands)
    (positive : length ≠ 0) : lowerForeignFromBytes kind length value = (do
      if let .point _ := kind then
        unless length == kind.byteLength do
          rejectLowering "foreign point decoding requires the curve's exact byte length"
      let chunks ← byteChunks length value
      let bytes ← lowerFixedBytesFromChunks length chunks
      let output ← cachedRow ("foreign_from_bytes:" ++ kind.nativeName, [bytes], some length)
        fun out => instruction "from_bytes" [("bytes", toJson bytes),
          ("type", toJson kind.nativeName), ("output", toJson out)]
      if let .point _ := kind then
        let roundtrip ← lowerForeignToBytes kind output
        for (original, encoded) in chunks.zip roundtrip.values do assertEqual original encoded
      pure output) := by
  have nonzero : (length == 0) = false := by simpa using positive
  cases kind
  case base curve =>
    simp only [lowerForeignFromBytes, nonzero, Bool.false_eq_true, ite_false]
    refine bind_congr fun chunks => bind_congr fun bytes => ?_
    cached_shape ("foreign_from_bytes:" ++ (Foreign.Kind.base curve).nativeName, [bytes],
      some length)
  case scalar curve =>
    simp only [lowerForeignFromBytes, nonzero, Bool.false_eq_true, ite_false]
    refine bind_congr fun chunks => bind_congr fun bytes => ?_
    cached_shape ("foreign_from_bytes:" ++ (Foreign.Kind.scalar curve).nativeName, [bytes],
      some length)
  case point curve =>
    simp only [lowerForeignFromBytes, nonzero, Bool.false_eq_true, ite_false]
    split
    · refine bind_congr fun chunks => bind_congr fun bytes => ?_
      cached_shape ("foreign_from_bytes:" ++ (Foreign.Kind.point curve).nativeName, [bytes],
        some length)
    · refine bind_congr fun _ => bind_congr fun chunks => bind_congr fun bytes => ?_
      cached_shape ("foreign_from_bytes:" ++ (Foreign.Kind.point curve).nativeName, [bytes],
        some length)

end Noctium.Verification.ReuseHelpers
