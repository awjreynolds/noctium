import Noctium.Verification.ReuseChunks

/-! Every byte leaf an accepted program lowers reads a value below 256, and
every Boolean it lowers reads zero or one. The proof follows the kinds of
expression that make them: unsigned values bounded by 255, byte strings held as
leaves, and Booleans. -/
namespace Noctium.Verification.ReuseNarrow

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseHelpers ReuseLowering ReuseFrame ReuseRuns ReuseBounds ReuseTactic ReuseChunks
  ReuseLeaves ReuseWhole

open_lowering lowerOpaqueBytes lowerOpaqueString lowerBytes rejectLowering selectOperands
  encodeByte lowerByteAtFromBytes lowerFixedByteAt lowerRawFixedByteAt lowerReversedBytes32ByteAt
  lowerFixedSlice lowerFixedConcat lowerFixedReverse encodeFixedBytes byteChunks
  lowerFixedBytesFromChunks lowerForeignToBytes lowerFixedByteHash lowerAlignedDigest
  lowerToBytes32Bytes lowerBoolGate lowerNativeToBool

/-- `text` reads a byte wherever the rows so far are accepted. A rejected
lowering has no accepted program. -/
def Small (state : LowerState) (text : String) : Prop :=
  Rejected state ∨ ByteText state.instructions.toList text

/-- Every leaf of a byte operand reads a byte. Packed operands have no leaves. -/
def Leaves (state : LowerState) (value : ByteOperands) : Prop :=
  value.packed = false → ∀ text ∈ value.values, Small state text

theorem Small.grows {before after : LowerState} {text : String} (small : Small before text)
    (grows : Grows before after) : Small after text :=
  small.imp (·.grows grows) (·.mono fun _ => grows.member)

theorem Leaves.grows {before after : LowerState} {value : ByteOperands}
    (leaves : Leaves before value) (grows : Grows before after) : Leaves after value :=
  fun open_ text member => (leaves open_ text member).grows grows

/-- What a byte operand of `length` bytes holds: leaves that each read a byte,
or chunks that together read one byte string. -/
def Holds (state : LowerState) (length : Nat) (value : ByteOperands) : Prop :=
  Leaves state value ∧ Whole state length value

theorem Holds.grows {before after : LowerState} {length : Nat} {value : ByteOperands}
    (holds : Holds before length value) (grows : Grows before after) : Holds after length value :=
  ⟨holds.1.grows grows, holds.2.grows grows⟩

/-- Leaves that each read a byte read one byte string together. -/
theorem whole_leaves {state : LowerState} {length : Nat} {value : ByteOperands}
    (open_ : value.packed = false) (count : value.values.length = length)
    (leaves : Leaves state value) : Whole state length value := by
  by_cases rejected : Rejected state
  · exact .inl (.inl rejected)
  refine .inr fun evaluate limit sizes => ⟨by simp [Counted, open_, count], .inr ?_⟩
  intro assignment accepted
  obtain ⟨xs, long, small, read⟩ := reads_leaves sizes.checks accepted fun text member =>
    (leaves open_ text member).resolve_left rejected
  exact ⟨_, ⟨xs, long.trans count, small, by simp [held, open_]⟩, read⟩

/-- `text` reads a native zero or one wherever the rows so far are accepted. -/
def Bit (state : LowerState) (text : String) : Prop :=
  Rejected state ∨ BitText state.instructions.toList text

theorem Bit.grows {before after : LowerState} {text : String} (bit : Bit before text)
    (grows : Grows before after) : Bit after text :=
  bit.imp (·.grows grows) (·.mono fun _ => grows.member)

theorem small_immediate (state : LowerState) {value : Nat} (low : value < 256) :
    Small state (fieldImmediate value) := .inr (.literal low)

theorem small_zero (state : LowerState) : Small state "0x00" := by
  have zero : fieldImmediate 0 = "0x00" := by decide
  exact zero ▸ small_immediate state (by decide)

theorem leaves_empty (state : LowerState) : Leaves state {values := []} := by simp [Leaves]

section Helpers

variable {layout : String → Json}

theorem small_copy {text : String} {state : LowerState} (traced : Traced layout state)
    (below : Below state.next text) (small : Small state text) :
    Small ((unary "copy" text "val").run state).2 ((unary "copy" text "val").run state).1 := by
  have keeps := keeps_copy (layout := layout) (clean := True) text
  have grows := (keeps.at state traced (.inr trivial) (by simpa using below)).2.1
  rcases cached_row (key := ("copy", [text], none)) (row := fun out => instruction "copy"
      [("val", toJson text), ("output", toJson out)]) keeps (by plain_key "copy") traced
      (by simpa using below) with rejected | ⟨_, named, row⟩
  · exact .inl rejected
  · refine (small.grows grows).imp id fun known => .copied known named ?_
    revert row
    read_plain_key "copy"
    exact id

theorem small_select {bit yes no : String} {state : LowerState} (traced : Traced layout state)
    (below : ∀ text ∈ [bit, yes, no], Below state.next text) (first : Small state yes)
    (second : Small state no) :
    Small ((selectOperands bit yes no).run state).2 ((selectOperands bit yes no).run state).1 := by
  by_cases same : yes = no
  · subst same
    simp only [selectOperands, beq_self_eq_true, ite_true]
    exact first
  have keeps := keeps_select (layout := layout) (clean := True) bit yes no
  have grows := (keeps.at state traced (.inr trivial) below).2.1
  rw [select_shape bit yes no same] at keeps grows ⊢
  rcases cached_row keeps (by plain_key "cond_select") traced below
    with rejected | ⟨_, named, row⟩
  · exact .inl rejected
  · rcases first.grows grows with rejected | one
    · exact .inl rejected
    refine (second.grows grows).imp id fun two => .chosen one two named (bit := bit) ?_
    revert row
    read_plain_key "cond_select"
    exact id

theorem bit_copy {text : String} {state : LowerState} (traced : Traced layout state)
    (below : Below state.next text) (bit : Bit state text) :
    Bit ((unary "copy" text "val").run state).2 ((unary "copy" text "val").run state).1 := by
  have keeps := keeps_copy (layout := layout) (clean := True) text
  have grows := (keeps.at state traced (.inr trivial) (by simpa using below)).2.1
  rcases cached_row (key := ("copy", [text], none)) (row := fun out => instruction "copy"
      [("val", toJson text), ("output", toJson out)]) keeps (by plain_key "copy") traced
      (by simpa using below) with rejected | ⟨_, named, row⟩
  · exact .inl rejected
  · refine (bit.grows grows).imp id fun known => .copied known named ?_
    revert row
    read_plain_key "copy"
    exact id

theorem bit_select {bit yes no : String} {state : LowerState} (traced : Traced layout state)
    (below : ∀ text ∈ [bit, yes, no], Below state.next text) (first : Bit state yes)
    (second : Bit state no) :
    Bit ((selectOperands bit yes no).run state).2 ((selectOperands bit yes no).run state).1 := by
  by_cases same : yes = no
  · subst same
    simp only [selectOperands, beq_self_eq_true, ite_true]
    exact first
  have keeps := keeps_select (layout := layout) (clean := True) bit yes no
  have grows := (keeps.at state traced (.inr trivial) below).2.1
  rw [select_shape bit yes no same] at keeps grows ⊢
  rcases cached_row keeps (by plain_key "cond_select") traced below
    with rejected | ⟨_, named, row⟩
  · exact .inl rejected
  · rcases first.grows grows with rejected | this
    · exact .inl rejected
    refine (second.grows grows).imp id fun other => .chosen this other named (bit := bit) ?_
    revert row
    read_plain_key "cond_select"
    exact id

theorem bit_test {left right : String} {state : LowerState} (traced : Traced layout state)
    (below : ∀ text ∈ [left, right], Below state.next text) :
    Bit ((binary "test_eq" left right).run state).2
      ((binary "test_eq" left right).run state).1 := by
  refine (cached_row (key := ("test_eq", [left, right], none)) (row := fun out =>
    instruction "test_eq" [("a", toJson left), ("b", toJson right), ("output", toJson out)])
    (keeps_binary (layout := layout) (clean := True) "test_eq" left right (by simp))
    (by plain_key "test_eq") traced below).imp id
      fun ⟨_, named, row⟩ => .tested (a := left) (b := right) named ?_
  revert row
  read_plain_key "test_eq"
  exact id

theorem bit_not {text : String} {state : LowerState} (traced : Traced layout state)
    (below : Below state.next text) :
    Bit ((unary "not" text).run state).2 ((unary "not" text).run state).1 := by
  refine (cached_row (key := ("not", [text], none)) (row := fun out =>
    instruction "not" [("a", toJson text), ("output", toJson out)])
    (keeps_unary (layout := layout) (clean := True) "not" text (by simp))
    (by plain_key "not") traced (by simpa using below)).imp id fun ⟨_, named, row⟩ =>
      .negated (a := text) named ?_
  revert row
  read_plain_key "not"
  exact id

/-- The two rows behind a cached gate. -/
private theorem gated_text {opcode left right out : String}
    (known : opcode ∈ ["and", "or", "xor"]) {state : LowerState} (named : Named out)
    (justified : Justified layout state ("typed_bool:" ++ opcode, [left, right], none) out) :
    BitText state.instructions.toList out := by
  generalize same : (("typed_bool:" ++ opcode, [left, right], none) : Zkir.ExpressionKey) = key
    at justified
  cases justified with
  | row plain =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl <;>
      exact absurd plain (by simp only [← same, compound]; decide)
  | nativeToBool => simp at same
  | jubjubPoint =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl <;> simp at same
  | @boolGate found first second middle _ among inner gate emitted =>
    rw [encodeByte_row] at emitted
    exact .gated among inner named gate emitted

/-- A gate gives the encoding of a typed Boolean. -/
theorem bit_gate {opcode left right : String} (known : opcode ∈ ["and", "or", "xor"])
    {state : LowerState} (traced : Traced layout state)
    (below : ∀ text ∈ [left, right], Below state.next text) :
    Bit ((lowerBoolGate opcode left right).run state).2
      ((lowerBoolGate opcode left right).run state).1 := by
  let first := (lowerNativeToBool left).run state
  let second := (lowerNativeToBool right).run first.2
  have shape : (lowerBoolGate opcode left right).run state =
      (boolGateTail opcode first.1 second.1).run second.2 := rfl
  obtain ⟨one, grows, left_⟩ := (keeps_nativeToBool (layout := layout) (clean := True) left).at
    state traced (.inr trivial) (by simpa using below left (by simp))
  obtain ⟨two, more, right_⟩ := (keeps_nativeToBool (layout := layout) (clean := True) right).at
    first.2 one (.inr trivial) (by simpa using (below right (by simp)).mono grows.next)
  have here : ∀ text ∈ [first.1, second.1], Below second.2.next text := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(left_ _ (List.mem_singleton_self _)).mono more.next,
      right_ _ (List.mem_singleton_self _)⟩
  have after := ((keeps_boolGateTail (clean := True) opcode first.1 second.1 known).at
    second.2 two (.inr trivial) here).1
  rw [shape]
  let key : Zkir.ExpressionKey := ("typed_bool:" ++ opcode, [first.1, second.1], none)
  have member : (key, ((boolGateTail opcode first.1 second.1).run second.2).1) ∈
      ((boolGateTail opcode first.1 second.1).run second.2).2.expressions := by
    cases hit : second.2.expressions.lookup key with
    | some out =>
      have run : (boolGateTail opcode first.1 second.1).run second.2 = (out, second.2) := by
        simp only [boolGateTail, StateT.run_bind, StateT.run_get, pure_bind]
        rw [show second.2.expressions.lookup ("typed_bool:" ++ opcode, [first.1, second.1], none) =
          some out from hit]
        rfl
      rw [run]
      exact ScalarValidationMeaning.lookup_member hit
    | none =>
      simp only [boolGateTail, StateT.run_bind, StateT.run_get, pure_bind]
      rw [show second.2.expressions.lookup ("typed_bool:" ++ opcode, [first.1, second.1], none) =
        none from hit]
      exact List.mem_cons_self ..
  refine after.cache.imp_right fun justified => ?_
  have held := justified _ _ member
  exact gated_text known (after.results _ _ member).named held

theorem small_byteAt {bytes : String} (index : Nat) {state : LowerState}
    (traced : Traced layout state) (below : Below state.next bytes) :
    Small ((lowerByteAtFromBytes index bytes).run state).2
      ((lowerByteAtFromBytes index bytes).run state).1 := by
  rw [byteAt_shape]
  let read := cachedRow ("nth", [bytes], some index) fun out =>
    instruction "nth" [("bytes", toJson bytes), ("index", toJson index), ("output", toJson out)]
  have keeps : Keeps True layout [bytes] read :=
    keeps_single rfl (by plain_key "nth") (fun _ out => nth_row layout bytes out index)
      (by row_names)
  have inside : ∀ text ∈ [bytes], Below state.next text := by simpa using below
  obtain ⟨middle, _, names⟩ := keeps.at state traced (.inr trivial) inside
  have next : ∀ text ∈ [(read.run state).1], Below (read.run state).2.next text := names
  have others := keeps_encodeByte (layout := layout) (clean := True) (read.run state).1
  have grows := (others.at _ middle (.inr trivial) next).2.1
  show Small ((encodeByte (read.run state).1).run (read.run state).2).2 _
  rw [encodeByte_shape] at others grows ⊢
  rcases cached_row keeps (by plain_key "nth") traced inside with rejected | ⟨_, inner, first⟩
  · exact .inl (rejected.grows grows)
  rcases cached_row others (by plain_key "encode_byte") middle next
    with rejected | ⟨rest, named, second⟩
  · exact .inl rejected
  refine .inr (.decoded (bytes := bytes) (index := index) (rest := rest) inner named
    (grows.member ?_) ?_)
  · revert first
    read_plain_key "nth"
    exact id
  · revert second
    read_plain_key "encode_byte"
    exact id

theorem small_constrained {maximum : Nat} (narrow : maximum ≤ 255) (value : String)
    (state : LowerState) : Small ((constrainUnsigned maximum value).run state).2 value := by
  unfold constrainUnsigned
  by_cases zero : maximum = 0
  · subst zero
    refine .inr (.zero ?_)
    show _ ∈ (state.instructions.push _).toList
    simp
  · have positive : (maximum == 0) = false := by simpa using zero
    have width : maximum.log2 + 1 ≤ 8 := by
      have := (Nat.log2_lt zero).mpr (Nat.lt_of_le_of_lt narrow (by decide : 255 < 2 ^ 8))
      omega
    refine .inr (.checked width ?_)
    simp only [positive]
    cases exact_ : maximum + 1 == 2 ^ (maximum.log2 + 1) with
    | true =>
      show _ ∈ (state.instructions.push _).toList
      simp
    | false =>
      show _ ∈ (((state.instructions.push _).push _).push _).toList
      simp

theorem small_member {value : ByteOperands} {state : LowerState} (leaves : Leaves state value)
    (open_ : value.packed = false) {index : Nat} (inside : index < value.values.length) :
    Small state value.values[index]! := by
  rw [getElem!_pos value.values index inside]
  exact leaves open_ _ (List.getElem_mem inside)

/-- The byte string a chunked byte is read from. -/
theorem keeps_packed (length : Nat) (value : ByteOperands) : Keeps True layout value.values
    (do lowerFixedBytesFromChunks length (← byteChunks length value)) := by keep

theorem small_fixedByteAt (length index : Nat) {value : ByteOperands} {state : LowerState}
    (traced : Traced layout state) (below : ∀ text ∈ value.values, Below state.next text)
    (leaves : Leaves state value) :
    Small ((lowerFixedByteAt length index value).run state).2
      ((lowerFixedByteAt length index value).run state).1 := by
  unfold lowerFixedByteAt
  by_cases outside : index ≥ length
  · simp only [outside, ite_true]
    exact small_zero _
  simp only [outside, ite_false]
  cases packed : value.packed with
  | false =>
    simp only [Bool.not_false, ite_true]
    by_cases counted : value.values.length = length
    · simp only [counted, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact small_member leaves packed (by omega)
    · have wrong : (value.values.length != length) = true := by simpa using counted
      simp only [wrong, ite_true]
      exact small_zero _
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    obtain ⟨middle, _, names⟩ :=
      (keeps_packed length value).at state traced (.inr trivial) below
    exact small_byteAt index middle (names _ (List.mem_singleton_self _))

theorem small_rawByteAt (length index : Nat) {bytes : String} {state : LowerState}
    (traced : Traced layout state) (below : Below state.next bytes) :
    Small ((lowerRawFixedByteAt length index bytes).run state).2
      ((lowerRawFixedByteAt length index bytes).run state).1 := by
  unfold lowerRawFixedByteAt
  by_cases outside : index ≥ length
  · simp only [outside, ite_true]
    exact small_zero _
  · simp only [outside, ite_false]
    exact small_byteAt index traced below

theorem small_reversedByteAt (index : Nat) {value : ByteOperands} {state : LowerState}
    (traced : Traced layout state) (below : ∀ text ∈ value.values, Below state.next text)
    (leaves : Leaves state value) :
    Small ((lowerReversedBytes32ByteAt index value).run state).2
      ((lowerReversedBytes32ByteAt index value).run state).1 := by
  unfold lowerReversedBytes32ByteAt
  by_cases outside : index ≥ 32
  · simp only [outside, ite_true]
    exact small_zero _
  · simp only [outside, ite_false]
    exact small_fixedByteAt 32 (31 - index) traced below leaves

/-- The operation returns chunks, or no operand at all. -/
def Flat (operation : StateM LowerState ByteOperands) : Prop :=
  ∀ state, (operation.run state).1.packed = false → (operation.run state).1.values = []

theorem Flat.leaves {operation : StateM LowerState ByteOperands} (flat : Flat operation)
    (state : LowerState) : Leaves (operation.run state).2 (operation.run state).1 :=
  fun open_ text member => by simp [flat state open_] at member

theorem flat_bind {first : StateM LowerState α} {next : α → StateM LowerState ByteOperands}
    (tail : ∀ value, Flat (next value)) : Flat (first >>= next) := fun _ => tail _ _

theorem flat_packed (values : List String) :
    Flat (pure {values, packed := true} : StateM LowerState ByteOperands) :=
  fun _ open_ => Bool.noConfusion open_

theorem flat_empty : Flat (pure {values := []} : StateM LowerState ByteOperands) :=
  fun _ _ => rfl

/-- The helpers already known to return chunks. -/
syntax "flat_known" : tactic
macro_rules | `(tactic| flat_known) => `(tactic| assumption)

/-- Prove that an operation returns chunks. -/
macro "flat" : tactic => `(tactic| repeat' (first
  | with_reducible exact flat_packed _
  | with_reducible exact flat_empty
  | with_reducible flat_known
  | with_reducible refine flat_bind fun _ => ?_
  | dsimp only
  | split))

theorem flat_encode (length : Nat) (bytes : String) : Flat (encodeFixedBytes length bytes) := by
  unfold encodeFixedBytes
  flat
macro_rules | `(tactic| flat_known) => `(tactic| exact flat_encode _ _)

theorem flat_digest (algorithm : String) (length : Nat) (alignment : Json) (operands : List String)
    (key : Zkir.ExpressionKey) :
    Flat (lowerAlignedDigest algorithm length alignment operands key) := by
  unfold lowerAlignedDigest
  flat
macro_rules | `(tactic| flat_known) => `(tactic| exact flat_digest _ _ _ _ _)

theorem flat_hash (algorithm : String) (length width : Nat) (value : ByteOperands) :
    Flat (lowerFixedByteHash algorithm length width value) := by
  unfold lowerFixedByteHash
  flat
macro_rules | `(tactic| flat_known) => `(tactic| exact flat_hash _ _ _ _)

theorem flat_foreign (kind : Foreign.Kind) (value : String) :
    Flat (lowerForeignToBytes kind value) := by
  unfold lowerForeignToBytes
  flat
macro_rules | `(tactic| flat_known) => `(tactic| exact flat_foreign _ _)

theorem flat_reverse (length : Nat) (value : ByteOperands) :
    Flat (lowerFixedReverse length value) := by
  unfold lowerFixedReverse
  flat
macro_rules | `(tactic| flat_known) => `(tactic| exact flat_reverse _ _)

theorem leaves_slice (length start stop : Nat) {value : ByteOperands} {state : LowerState}
    (leaves : Leaves state value) :
    Leaves ((lowerFixedSlice length start stop value).run state).2
      ((lowerFixedSlice length start stop value).run state).1 := by
  unfold lowerFixedSlice
  split
  · exact leaves_empty _
  dsimp only
  split
  · exact leaves_empty _
  cases packed : value.packed with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    refine Flat.leaves ?_ state
    flat
  | false =>
    simp only [Bool.not_false, ite_true]
    have inner : ∀ {later : LowerState}, Grows state later →
        Leaves later {values := (value.values.drop start).take (stop - start)} :=
      fun grows _ text member => (leaves packed text
        (List.mem_of_mem_drop (List.mem_of_mem_take member))).grows grows
    split
    · exact inner (grows_push _ (Nat.le_refl _) fun _ member => member)
    · exact inner (Grows.refl _)

theorem leaves_concat (first second : Nat) {left right : ByteOperands} {state : LowerState}
    (one : Leaves state left) (two : Leaves state right) :
    Leaves ((lowerFixedConcat first second left right).run state).2
      ((lowerFixedConcat first second left right).run state).1 := by
  unfold lowerFixedConcat
  split
  · exact two
  split
  · exact one
  split
  · next both =>
    have open_ : left.packed = false ∧ right.packed = false := by simpa using both
    have inner : ∀ {later : LowerState}, Grows state later →
        Leaves later {values := left.values ++ right.values} := fun grows _ text member =>
      (List.mem_append.mp member).elim (fun held => (one open_.1 text held).grows grows)
        fun held => (two open_.2 text held).grows grows
    split
    · exact inner (grows_push _ (Nat.le_refl _) fun _ member => member)
    · exact inner (Grows.refl _)
  · refine Flat.leaves ?_ state
    flat

end Helpers

/-- `text` reads a native value of at most `width` bytes. -/
def Chunk (state : LowerState) (width : Nat) (text : String) : Prop :=
  ∀ evaluate limit, Sizes evaluate limit → Known evaluate state [text] fun found =>
    ∃ x, x < 256 ^ width ∧ found = [.native x]

theorem Chunk.grows {before after : LowerState} {width : Nat} {text : String}
    (chunk : Chunk before width text) (grows : Grows before after) : Chunk after width text :=
  fun evaluate limit sizes => (chunk evaluate limit sizes).grows grows

/-- What the source type of a value says about its text. An unsigned type gives a
bound when its maximum is below 256, or is the largest value of 1 to 31 bytes. -/
def Typed (ty : Ty) (value : String) (state : LowerState) : Prop :=
  (∀ maximum, maximum ≤ 255 → ty = .uint maximum → Small state value) ∧
    (ty = .bool → Bit state value) ∧
      ∀ width, 0 < width → width ≤ 31 → ty = .uint (2 ^ (8 * width) - 1) →
        Chunk state width value

theorem Typed.grows {ty : Ty} {value : String} {before after : LowerState}
    (typed : Typed ty value before) (grows : Grows before after) : Typed ty value after :=
  ⟨fun maximum narrow same => (typed.1 maximum narrow same).grows grows,
    fun same => (typed.2.1 same).grows grows,
    fun width some_ fits same => (typed.2.2 width some_ fits same).grows grows⟩

theorem Typed.unsigned {maximum : Nat} {value : String} {state : LowerState}
    (small : maximum ≤ 255 → Small state value)
    (chunk : ∀ width, 0 < width → width ≤ 31 → maximum = 2 ^ (8 * width) - 1 →
      Chunk state width value) : Typed (.uint maximum) value state :=
  ⟨fun _ narrow same => small (by cases same; exact narrow), by simp,
    fun width some_ fits same => chunk width some_ fits (by cases same; rfl)⟩

theorem Typed.flag {value : String} {state : LowerState} (bit : Bit state value) :
    Typed .bool value state := ⟨by simp, fun _ => bit, by simp⟩

/-- Other types say nothing here. -/
theorem Typed.silent {ty : Ty} {value : String} {state : LowerState}
    (plain : (∀ maximum, ty ≠ .uint maximum) ∧ ty ≠ .bool) : Typed ty value state :=
  ⟨fun _ _ same => absurd same (plain.1 _), fun same => absurd same plain.2,
    fun _ _ _ same => absurd same (plain.1 _)⟩

/-- The names in scope at `state` hold what the source types in `env` say, and a
byte string name holds a byte string of its length. -/
structure Scoped (env : TypeEnv) (state : LowerState) : Prop where
  values : ∀ name ty, env.lookup name = some ty →
    Typed ty ((state.aliases.lookup name).getD ("%input_" ++ name)) state
  bytes : ∀ name length value, env.lookup name = some (.bytes length) →
    state.byteAliases.lookup name = some value → Holds state length value

/-- A point of a lowering where expressions typed in `env` can be lowered. -/
structure Here (layout : String → Json) (env : TypeEnv) (state : LowerState) : Prop where
  traced : Traced layout state
  scope : Scoped env state

section Narrow

variable {layout : String → Json} {env : TypeEnv} {caps : Capabilities}

theorem Here.run [Texts α] {operation : StateM LowerState α} {state : LowerState}
    {names : List String} (here : Here layout env state) (keeps : Keeps True layout names operation)
    (still : Still operation) (below : ∀ text ∈ names, Below state.next text) :
    Here layout env (operation.run state).2 ∧ Grows state (operation.run state).2 ∧
      ∀ text ∈ texts (operation.run state).1, Below (operation.run state).2.next text := by
  obtain ⟨traced, grows, names⟩ := keeps.at state here.traced (.inr trivial) below
  obtain ⟨aliases, byteAliases⟩ := still state
  refine ⟨⟨traced, ?_, ?_⟩, grows, names⟩
  · intro name ty found
    rw [aliases]
    exact (here.scope.values name ty found).grows grows
  · intro name length value typed found
    rw [byteAliases] at found
    exact (here.scope.bytes name length value typed found).grows grows

theorem Here.step [Texts α] {operation : StateM LowerState α} {state : LowerState}
    (here : Here layout env state) (keeps : Keeps True layout [] operation)
    (still : Still operation) :
    Here layout env (operation.run state).2 ∧ Grows state (operation.run state).2 ∧
      ∀ text ∈ texts (operation.run state).1, Below (operation.run state).2.next text :=
  here.run keeps still (by simp)

theorem Here.scalar {state : LowerState} (here : Here layout env state) (name value : String)
    {ty : Ty} (plain : ∀ length, ty ≠ .bytes length) (below : Below state.next value)
    (typed : Typed ty value state) :
    Here layout ((name, ty) :: env) {state with aliases := (name, value) :: state.aliases} := by
  obtain ⟨traced, grows⟩ := rename here.traced (aliases := (name, value) :: state.aliases)
    (byteAliases := state.byteAliases) (fun found text member => by
      rcases List.mem_cons.mp member with same | old
      · cases same; exact below
      · exact here.traced.aliases found text old) here.traced.byteAliases
  refine ⟨traced, ?_, ?_⟩
  · intro found other known
    cases same : found == name with
    | true =>
      simp only [List.lookup, same, Option.some.injEq] at known ⊢
      exact known ▸ typed.grows grows
    | false =>
      simp only [List.lookup, same] at known ⊢
      exact (here.scope.values found other known).grows grows
  · intro found length bytes typed held
    cases same : found == name with
    | true =>
      simp only [List.lookup, same, Option.some.injEq] at typed
      exact absurd typed (plain length)
    | false =>
      simp only [List.lookup, same] at typed
      exact (here.scope.bytes found length bytes typed held).grows grows

theorem Here.byteString {state : LowerState} (here : Here layout env state) (name : String)
    {value : ByteOperands} {length : Nat} (below : ∀ text ∈ value.values, Below state.next text)
    (holds : Holds state length value) :
    Here layout ((name, .bytes length) :: env)
      {state with byteAliases := (name, value) :: state.byteAliases} := by
  obtain ⟨traced, grows⟩ := rename here.traced (aliases := state.aliases)
    (byteAliases := (name, value) :: state.byteAliases) here.traced.aliases
    fun found bytes member => by
      rcases List.mem_cons.mp member with same | old
      · cases same; exact below
      · exact here.traced.byteAliases found bytes old
  refine ⟨traced, ?_, ?_⟩
  · intro found other known
    cases same : found == name with
    | true =>
      simp only [List.lookup, same, Option.some.injEq] at known
      exact .silent (by simp [← known])
    | false =>
      simp only [List.lookup, same] at known
      exact (here.scope.values found other known).grows grows
  · intro found width bytes typed held
    cases same : found == name with
    | true =>
      simp only [List.lookup, same, Option.some.injEq, Ty.bytes.injEq] at typed held
      exact typed ▸ held ▸ holds.grows grows
    | false =>
      simp only [List.lookup, same] at typed held
      exact (here.scope.bytes found width bytes typed held).grows grows

theorem Here.asserted {state : LowerState} (here : Here layout env state) {text : String}
    (below : Below state.next text) :
    Here layout env ((emit "assert" [("cond", toJson text)]).run state).2 := by
  have keeps : Keeps True layout [text] (emit "assert" [("cond", toJson text)]) := by keep
  obtain ⟨traced, grows, _⟩ := keeps.at state here.traced (.inr trivial) (by simpa using below)
  exact ⟨traced, fun name ty found => (here.scope.values name ty found).grows grows,
    fun name length value typed found =>
      (here.scope.bytes name length value typed found).grows grows⟩

private theorem type_uint {found : Ty} {maximum : Nat} (equal : (found == .uint maximum) = true) :
    found = .uint maximum := by
  cases found <;> simp_all [BEq.beq, instBEqTy.beq]

private theorem type_bool {found : Ty} (equal : (found == .bool) = true) : found = .bool := by
  cases found <;> simp_all [BEq.beq, instBEqTy.beq]

private theorem type_bytes {found : Ty} {length : Nat} (equal : (found == .bytes length) = true) :
    found = .bytes length := by
  cases found <;> simp_all [BEq.beq, instBEqTy.beq]

theorem seq_ok {first : Except ε PUnit} {next : PUnit → Except ε α} {result : α} :
    first >>= next = .ok result ↔ first = .ok () ∧ next () = .ok result := by
  cases first <;> simp [bind, Except.bind]

theorem ite_ok {test : Prop} [Decidable test] {yes no : Except ε α} {result : α} :
    (if test then yes else no) = .ok result ↔
      (test ∧ yes = .ok result) ∨ (¬test ∧ no = .ok result) := by
  split <;> simp [*]

theorem throw_ok {message : ε} {result : α} :
    ((throw message : Except ε α) = .ok result) ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw]

/-- Split an accepted validation into the checks it made. -/
macro "checked " valid:ident : tactic => `(tactic|
  simp only [Expr.validate, seq_ok, ite_ok, throw_ok, false_and, and_false, false_or, or_false,
    reduceCtorEq] at $valid:ident)

/-- The two conversions a byte read looks through. -/
def lookedThrough : Expr ty → _root_.Bool
  | .toBytes32 _ | .reverseBytes32 _ => true
  | _ => false

private theorem lookedThrough_same {first second : Ty} {left : Expr first} {right : Expr second}
    (types : first = second) (same : left ≍ right) : lookedThrough left = lookedThrough right := by
  subst types
  cases same
  rfl

theorem lowerExpr_bytesAt {length : Nat} (value : Expr (.bytes length)) (index : Nat)
    (plain : lookedThrough value = false) :
    lowerExpr (.bytesAt value index) = lowerBytes value >>= lowerFixedByteAt length index := by
  have notTo : ∀ (source : Ty) (part : Expr source), length = 32 → value ≍ part.toBytes32 →
      False := fun _ part width same => by
    have looked := lookedThrough_same (by rw [width]) same
    rw [plain] at looked
    exact Bool.noConfusion looked
  have notReverse : ∀ (part : Expr (.bytes 32)), length = 32 → value ≍ part.reverseBytes32 →
      False := fun part width same => by
    have looked := lookedThrough_same (by rw [width]) same
    rw [plain] at looked
    exact Bool.noConfusion looked
  rw [lowerExpr]
  · exact notTo
  · exact notReverse

/-- What holds for unsigned expressions of a bounded size. -/
private def Unsigned (layout : String → Json) (size : Nat) : Prop :=
  ∀ {caps : Capabilities} {env : TypeEnv} {maximum : Nat} (value : Expr (.uint maximum)),
    sizeOf value ≤ size → maximum ≤ 255 → value.validate caps env = .ok () →
    ∀ {state : LowerState}, Here layout env state →
      Small ((lowerExpr value).run state).2 ((lowerExpr value).run state).1

private def Chunked (layout : String → Json) (size : Nat) : Prop :=
  ∀ {caps : Capabilities} {env : TypeEnv} {maximum : Nat} (value : Expr (.uint maximum)),
    sizeOf value ≤ size → ∀ width, 0 < width → width ≤ 31 → maximum = 2 ^ (8 * width) - 1 →
    value.validate caps env = .ok () → ∀ {state : LowerState}, Here layout env state →
      Chunk ((lowerExpr value).run state).2 width ((lowerExpr value).run state).1

private def ByteString (layout : String → Json) (size : Nat) : Prop :=
  ∀ {caps : Capabilities} {env : TypeEnv} {length : Nat} (value : Expr (.bytes length)),
    sizeOf value ≤ size → value.validate caps env = .ok () →
    ∀ {state : LowerState}, Here layout env state →
      Holds ((lowerBytes value).run state).2 length ((lowerBytes value).run state).1

private def Boolean (layout : String → Json) (size : Nat) : Prop :=
  ∀ {caps : Capabilities} {env : TypeEnv} (value : Expr .bool),
    sizeOf value ≤ size → value.validate caps env = .ok () →
    ∀ {state : LowerState}, Here layout env state →
      Bit ((lowerExpr value).run state).2 ((lowerExpr value).run state).1

/-- A Native widened from a byte is lowered as that byte. -/
private theorem widened_small {size : Nat} (scalars : Unsigned layout size) {source : Ty}
    (value : Expr source) (wide : Native.isWidenedByte value = true) (fits : sizeOf value ≤ size)
    (valid : value.validate caps env = .ok ()) {state : LowerState}
    (here : Here layout env state) :
    Small ((lowerExpr value).run state).2 ((lowerExpr value).run state).1 := by
  unfold Native.isWidenedByte at wide
  split at wide
  · next maximum value =>
    simp only [Expr.cast.sizeOf_spec] at fits
    checked valid
    simp only [lowerExpr]
    exact scalars (caps := caps) value (by omega) (by simpa using wide) valid.2.2.2 here
  · cases wide

private theorem unsigned_step (fab : FabLayouts layout) {size : Nat}
    (scalars : Unsigned layout size) (chunks : Chunked layout size)
    (strings : ByteString layout size)
    (bools : Boolean layout size) : Unsigned layout (size + 1) := by
  intro caps env maximum value fits narrow valid state here
  have go : ∀ {ty} (part : Expr ty) {env : TypeEnv} {state : LowerState}, Here layout env state →
      Here layout env ((lowerExpr part).run state).2 ∧
        Grows state ((lowerExpr part).run state).2 ∧
        Below ((lowerExpr part).run state).2.next ((lowerExpr part).run state).1 :=
    fun part _ _ here =>
      have step := here.step (keeps_lowerExpr fab part) (still_lowerExpr part)
      ⟨step.1, step.2.1, step.2.2 _ (List.mem_singleton_self _)⟩
  have goBytes : ∀ {length} (part : Expr (.bytes length)) {env : TypeEnv} {state : LowerState},
      Here layout env state → Here layout env ((lowerBytes part).run state).2 ∧
        Grows state ((lowerBytes part).run state).2 ∧
          ∀ text ∈ ((lowerBytes part).run state).1.values,
          Below ((lowerBytes part).run state).2.next text :=
    fun part _ _ here => here.step (keeps_lowerBytes fab part) (still_lowerBytes part)
  cases value with
  | uint _ value =>
    checked valid
    simp only [lowerExpr]
    exact small_immediate _ (by omega)
  | ref name =>
    simp only [Expr.validate, seq_ok] at valid
    simp only [lowerExpr]
    refine (here.scope.values name _ ?_).1 maximum narrow rfl
    cases found : env.lookup name with
    | none => simp [found] at valid
    | some ty =>
      cases same : ty == .uint maximum with
      | true => rw [type_uint same]
      | false => simp [found, same] at valid
  | copyValue value =>
    simp only [Expr.copyValue.sizeOf_spec] at fits
    checked valid
    simp only [lowerExpr]
    obtain ⟨middle, _, below⟩ := go value here
    exact small_copy middle.traced below (scalars value (by omega) narrow valid here)
  | disclose span value =>
    simp only [Expr.disclose.sizeOf_spec] at fits
    checked valid
    simp only [lowerExpr]
    exact scalars value (by omega) narrow valid here
  | usub left right =>
    simp only [lowerExpr]
    exact small_constrained narrow _ _
  | uadd left right =>
    simp only [lowerExpr]
    exact small_constrained narrow _ _
  | umul left right =>
    simp only [lowerExpr]
    exact small_constrained narrow _ _
  | cast _ value =>
    simp only [lowerExpr]
    exact small_constrained narrow _ _
  | inv value => checked valid
  | fromBytes32 value =>
    checked valid
    exact absurd valid.2.1 (by rintro ((same | same) | same) <;> cases same)
  | fromBytes value =>
    checked valid
    exact absurd valid.1 (by rintro (same | same) <;> cases same)
  | select condition yes no =>
    simp only [Expr.select.sizeOf_spec] at fits
    checked valid
    simp only [lowerExpr]
    obtain ⟨first, _, one⟩ := go condition here
    obtain ⟨second, grown, two⟩ := go yes first
    obtain ⟨third, more, three⟩ := go no second
    have left := scalars yes (by omega) narrow valid.2.2.2.2.1 first
    have right := scalars no (by omega) narrow valid.2.2.2.2.2 second
    refine small_select third.traced ?_ (left.grows more) right
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro text (rfl | rfl | rfl)
    · exact (one.mono grown.next).mono more.next
    · exact two.mono more.next
    · exact three
  | assertE condition body =>
    simp only [Expr.assertE.sizeOf_spec] at fits
    checked valid
    simp only [lowerExpr]
    obtain ⟨first, _, below⟩ := go condition here
    exact scalars body (by omega) narrow valid.2 (first.asserted below)
  | @bytesAt length value index =>
    simp only [Expr.bytesAt.sizeOf_spec] at fits
    checked valid
    have general : Small ((lowerBytes value >>= lowerFixedByteAt length index).run state).2
        ((lowerBytes value >>= lowerFixedByteAt length index).run state).1 := by
      obtain ⟨first, _, below⟩ := goBytes value here
      exact small_fixedByteAt _ index first.traced below
        (strings value (by omega) valid.1 here).1
    cases value
    case toBytes32 value =>
      simp only [Expr.toBytes32.sizeOf_spec] at fits
      have inner := valid.1
      checked inner
      obtain ⟨first, _, below⟩ := go value here
      simp only [lowerExpr, StateT.run_bind]
      cases wide : Native.isWidenedByte value with
      | true =>
        simp only [ite_true]
        refine small_fixedByteAt 32 index first.traced ?_ ?_
        · intro text member
          rcases List.mem_cons.mp member with rfl | other
          · exact below
          · rw [(List.mem_replicate.mp other).2]
            exact Below.zero _
        · intro _ text member
          rcases List.mem_cons.mp member with rfl | other
          · exact widened_small scalars value wide (by omega) inner.2.2 here
          · rw [(List.mem_replicate.mp other).2]
            exact small_zero _
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        obtain ⟨second, _, bytes⟩ := (keeps_toBytes (layout := layout) (clean := True)
          ((lowerExpr value).run state).1).at _ first.traced (.inr trivial) (by simpa using below)
        exact small_rawByteAt 32 index second (bytes _ (List.mem_singleton_self _))
    case reverseBytes32 value =>
      simp only [Expr.reverseBytes32.sizeOf_spec] at fits
      have inner := valid.1
      checked inner
      obtain ⟨first, _, below⟩ := goBytes value here
      simp only [lowerExpr]
      exact small_reversedByteAt index first.traced below
        (strings value (by omega) inner.2 here).1
    all_goals
      rw [lowerExpr_bytesAt _ index rfl]
      exact general
  | @letE source _ name value body =>
    simp only [Expr.letE.sizeOf_spec] at fits
    checked valid
    cases source with
    | bytes length =>
      simp only [lowerExpr]
      obtain ⟨first, _, below⟩ := goBytes value here
      exact scalars body (by omega) narrow valid.2
        (first.byteString name below (strings value (by omega) valid.1 here))
    | uint bound =>
      simp only [lowerExpr]
      obtain ⟨first, _, below⟩ := go value here
      exact scalars body (by omega) narrow valid.2
        (first.scalar name _ (by simp) below (.unsigned
          (fun narrow => scalars value (by omega) narrow valid.1 here)
          fun width some_ fits same =>
            chunks value (by omega) width some_ fits same valid.1 here))
    | bool =>
      simp only [lowerExpr]
      obtain ⟨first, _, below⟩ := go value here
      exact scalars body (by omega) narrow valid.2 (first.scalar name _ (by simp) below
        (.flag (bools value (by omega) valid.1 here)))
    | opaqueBytes =>
      simp only [lowerExpr]
      have step := here.step (keeps_lowerOpaqueBytes fab value) (still_lowerOpaqueBytes value)
      exact scalars body (by omega) narrow valid.2 (step.1.scalar name _ (by simp)
        (step.2.2 _ (List.mem_singleton_self _)) (.silent (by simp)))
    | opaqueString =>
      simp only [lowerExpr]
      have step := here.step (keeps_lowerOpaqueString fab value) (still_lowerOpaqueString value)
      exact scalars body (by omega) narrow valid.2 (step.1.scalar name _ (by simp)
        (step.2.2 _ (List.mem_singleton_self _)) (.silent (by simp)))
    | _ =>
      simp only [lowerExpr]
      obtain ⟨first, _, below⟩ := go value here
      exact scalars body (by omega) narrow valid.2
        (first.scalar name _ (by simp) below (.silent (by simp)))

theorem chunk_copy {width : Nat} {text : String} {state : LowerState}
    (traced : Traced layout state) (below : Below state.next text)
    (chunk : Chunk state width text) :
    Chunk ((unary "copy" text "val").run state).2 width
      ((unary "copy" text "val").run state).1 := fun evaluate limit sizes => by
  have inside : ∀ name ∈ [text], Below state.next name := by simpa using below
  have grows := ((keeps_copy (layout := layout) (clean := True) text).at state traced
    (.inr trivial) inside).2.1
  rcases (chunk evaluate limit sizes).grows grows with loose | reads
  · exact .inl loose
  have copies := (known_copies sizes traced inside).2
  simp only [List.mapM_cons, List.mapM_nil] at copies
  rcases copies with loose | same
  · exact .inl loose
  refine .inr fun assignment accepted => ?_
  obtain ⟨found, kind, read⟩ := reads assignment accepted
  exact ⟨found, kind, same assignment accepted found read⟩

theorem chunk_constrained {maximum width : Nat} (some_ : 0 < width) (fits : width ≤ 31)
    (bound : maximum = 2 ^ (8 * width) - 1) (value : String) (state : LowerState) :
    Chunk ((constrainUnsigned maximum value).run state).2 width value := by
  subst bound
  exact fun _ _ sizes => known_constrained some_ fits _ _ sizes

/-- A text that reads a byte reads a value of any width. -/
theorem chunk_small {width : Nat} (some_ : 0 < width) {text : String} {state : LowerState}
    (small : Small state text) : Chunk state width text := fun _ _ sizes => by
  rcases small with rejected | byte
  · exact .inl (.inl rejected)
  refine .inr fun assignment accepted => ?_
  obtain ⟨x, low, read⟩ := byte.reads sizes.checks accepted
  exact ⟨_, ⟨x, Nat.lt_of_lt_of_le low (Nat.le_self_pow (by omega) 256), rfl⟩, reads_one.mpr read⟩

private theorem chunked_step (fab : FabLayouts layout) {size : Nat}
    (scalars : Unsigned layout size) (chunks : Chunked layout size)
    (strings : ByteString layout size)
    (bools : Boolean layout size) : Chunked layout (size + 1) := by
  intro caps env maximum value fits width some_ wide bound valid state here
  have go : ∀ {ty} (part : Expr ty) {env : TypeEnv} {state : LowerState}, Here layout env state →
      Here layout env ((lowerExpr part).run state).2 ∧
        Grows state ((lowerExpr part).run state).2 ∧
        Below ((lowerExpr part).run state).2.next ((lowerExpr part).run state).1 :=
    fun part _ _ here =>
      have step := here.step (keeps_lowerExpr fab part) (still_lowerExpr part)
      ⟨step.1, step.2.1, step.2.2 _ (List.mem_singleton_self _)⟩
  have goBytes : ∀ {length} (part : Expr (.bytes length)) {env : TypeEnv} {state : LowerState},
      Here layout env state → Here layout env ((lowerBytes part).run state).2 ∧
        Grows state ((lowerBytes part).run state).2 ∧
          ∀ text ∈ ((lowerBytes part).run state).1.values,
          Below ((lowerBytes part).run state).2.next text :=
    fun part _ _ here => here.step (keeps_lowerBytes fab part) (still_lowerBytes part)
  cases value with
  | uint _ value =>
    checked valid
    simp only [lowerExpr]
    have large : 2 ^ (8 * width) = 256 ^ width := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    have positive : 0 < 256 ^ width := Nat.pow_pos (by decide)
    have low : value < 256 ^ width := by omega
    have most : 256 ^ width ≤ 256 ^ 31 := Nat.pow_le_pow_right (by decide) wide
    have canonical : value < Field.modulus := Nat.lt_of_lt_of_le low (Nat.le_trans most (by decide))
    exact fun _ _ _ => .inr fun assignment _ => ⟨_, ⟨value, low, rfl⟩, reads_one.mpr
      (ReusePacking.read_immediate assignment canonical)⟩
  | ref name =>
    simp only [Expr.validate, seq_ok] at valid
    simp only [lowerExpr]
    refine (here.scope.values name (.uint maximum) ?_).2.2 width some_ wide
      (congrArg _ bound)
    cases found : env.lookup name with
    | none => simp [found] at valid
    | some ty =>
      cases same : ty == .uint maximum with
      | true => rw [type_uint same]
      | false => simp [found, same] at valid
  | copyValue value =>
    simp only [Expr.copyValue.sizeOf_spec] at fits
    checked valid
    simp only [lowerExpr]
    obtain ⟨middle, _, below⟩ := go value here
    exact chunk_copy middle.traced below (chunks value (by omega) width some_ wide bound valid here)
  | disclose span value =>
    simp only [Expr.disclose.sizeOf_spec] at fits
    checked valid
    simp only [lowerExpr]
    exact chunks value (by omega) width some_ wide bound valid here
  | usub left right =>
    simp only [lowerExpr]
    exact chunk_constrained some_ wide bound _ _
  | uadd left right =>
    simp only [lowerExpr]
    exact chunk_constrained some_ wide bound _ _
  | umul left right =>
    simp only [lowerExpr]
    exact chunk_constrained some_ wide bound _ _
  | cast _ value =>
    simp only [lowerExpr]
    exact chunk_constrained some_ wide bound _ _
  | inv value => checked valid
  | fromBytes32 value =>
    checked valid
    exact absurd valid.2.1 (by rintro ((same | same) | same) <;> cases same)
  | fromBytes value =>
    checked valid
    exact absurd valid.1 (by rintro (same | same) <;> cases same)
  | select condition yes no =>
    simp only [Expr.select.sizeOf_spec] at fits
    checked valid
    simp only [lowerExpr]
    obtain ⟨first, _, one⟩ := go condition here
    obtain ⟨second, grown, two⟩ := go yes first
    obtain ⟨third, more, three⟩ := go no second
    have left := chunks yes (by omega) width some_ wide bound valid.2.2.2.2.1 first
    have right := chunks no (by omega) width some_ wide bound valid.2.2.2.2.2 second
    refine fun _ _ sizes => known_select third.traced ?_ sizes ((left.grows more) _ _ sizes)
      (right _ _ sizes)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro text (rfl | rfl | rfl)
    · exact (one.mono grown.next).mono more.next
    · exact two.mono more.next
    · exact three
  | assertE condition body =>
    simp only [Expr.assertE.sizeOf_spec] at fits
    checked valid
    simp only [lowerExpr]
    obtain ⟨first, _, below⟩ := go condition here
    exact chunks body (by omega) width some_ wide bound valid.2 (first.asserted below)
  | bytesAt value index =>
    have small := unsigned_step fab scalars chunks strings bools (.bytesAt value index) fits
      (Nat.le_refl _) valid here
    exact chunk_small some_ small
  | @letE source _ name value body =>
    simp only [Expr.letE.sizeOf_spec] at fits
    checked valid
    cases source with
    | bytes length =>
      simp only [lowerExpr]
      obtain ⟨first, _, below⟩ := goBytes value here
      exact chunks body (by omega) width some_ wide bound valid.2
        (first.byteString name below (strings value (by omega) valid.1 here))
    | uint other =>
      simp only [lowerExpr]
      obtain ⟨first, _, below⟩ := go value here
      exact chunks body (by omega) width some_ wide bound valid.2
        (first.scalar name _ (by simp) below (.unsigned
          (fun narrow => scalars value (by omega) narrow valid.1 here)
          fun width some_ fits same =>
            chunks value (by omega) width some_ fits same valid.1 here))
    | bool =>
      simp only [lowerExpr]
      obtain ⟨first, _, below⟩ := go value here
      exact chunks body (by omega) width some_ wide bound valid.2 (first.scalar name _ (by simp)
        below (.flag (bools value (by omega) valid.1 here)))
    | opaqueBytes =>
      simp only [lowerExpr]
      have step := here.step (keeps_lowerOpaqueBytes fab value) (still_lowerOpaqueBytes value)
      exact chunks body (by omega) width some_ wide bound valid.2 (step.1.scalar name _ (by simp)
        (step.2.2 _ (List.mem_singleton_self _)) (.silent (by simp)))
    | opaqueString =>
      simp only [lowerExpr]
      have step := here.step (keeps_lowerOpaqueString fab value) (still_lowerOpaqueString value)
      exact chunks body (by omega) width some_ wide bound valid.2 (step.1.scalar name _ (by simp)
        (step.2.2 _ (List.mem_singleton_self _)) (.silent (by simp)))
    | _ =>
      simp only [lowerExpr]
      obtain ⟨first, _, below⟩ := go value here
      exact chunks body (by omega) width some_ wide bound valid.2
        (first.scalar name _ (by simp) below (.silent (by simp)))

theorem small_copies : ∀ {values : List String} {state : LowerState}, Traced layout state →
    (∀ text ∈ values, Below state.next text) → (∀ text ∈ values, Small state text) →
    ∀ text ∈ ((values.mapM fun value => unary "copy" value "val").run state).1,
      Small ((values.mapM fun value => unary "copy" value "val").run state).2 text
  | [], _, _, _, _ => by
    rw [List.mapM_nil]
    intro text member
    cases member
  | value :: rest, state, traced, below, small => by
    rw [List.mapM_cons]
    obtain ⟨first, grows, _⟩ := (keeps_copy (layout := layout) (clean := True) value).at state
      traced (.inr trivial) (by simpa using below value (by simp))
    have others : ∀ text ∈ rest, Below ((unary "copy" value "val").run state).2.next text :=
      fun text member => (below text (List.mem_cons_of_mem _ member)).mono grows.next
    have copies : Keeps True layout rest (rest.mapM fun value => unary "copy" value "val") :=
      Keeps.mapTexts fun text member => (keeps_copy text).weaken (by simpa using .inl member)
    obtain ⟨_, more, _⟩ := copies.at _ first (.inr trivial) others
    intro text member
    rcases List.mem_cons.mp member with rfl | old
    · exact (small_copy traced (below value (by simp)) (small value (by simp))).grows more
    · exact small_copies first others (fun text member =>
        (small text (List.mem_cons_of_mem _ member)).grows grows) text old

theorem whole_copies {length : Nat} {value : ByteOperands} {state : LowerState}
    (traced : Traced layout state) (below : ∀ text ∈ value.values, Below state.next text)
    (whole : Whole state length value) :
    let step := (value.values.mapM fun text => unary "copy" text "val").run state
    Whole step.2 length {value with values := step.1} := by
  have copies : Keeps True layout value.values
      (value.values.mapM fun text => unary "copy" text "val") :=
    Keeps.mapTexts fun text member => (keeps_copy text).weaken (by simpa using .inl member)
  have grows := (copies.at state traced (.inr trivial) below).2.1
  refine (whole.grows grows).imp_right fun known evaluate limit sizes => ?_
  obtain ⟨counted, reads⟩ := known evaluate limit sizes
  obtain ⟨long, same⟩ := known_copies sizes traced below
  refine ⟨long.trans counted, ?_⟩
  rcases reads with loose | reads
  · exact .inl loose
  rcases same with loose | same
  · exact .inl loose
  refine .inr fun assignment accepted => ?_
  obtain ⟨values, held, read⟩ := reads assignment accepted
  exact ⟨values, held, same assignment accepted values read⟩

private theorem leaves_step (fab : FabLayouts layout) {size : Nat}
    (scalars : Unsigned layout size) (chunks : Chunked layout size)
    (strings : ByteString layout size)
    (bools : Boolean layout size) {length : Nat} (value : Expr (.bytes length))
    (fits : sizeOf value ≤ size + 1) (valid : value.validate caps env = .ok ())
    {state : LowerState} (here : Here layout env state) :
    Leaves ((lowerBytes value).run state).2 ((lowerBytes value).run state).1 := by
  have go : ∀ {ty} (part : Expr ty) {env : TypeEnv} {state : LowerState}, Here layout env state →
      Here layout env ((lowerExpr part).run state).2 ∧
        Below ((lowerExpr part).run state).2.next ((lowerExpr part).run state).1 :=
    fun part _ _ here =>
      have step := here.step (keeps_lowerExpr fab part) (still_lowerExpr part)
      ⟨step.1, step.2.2 _ (List.mem_singleton_self _)⟩
  have goBytes : ∀ {length} (part : Expr (.bytes length)) {env : TypeEnv} {state : LowerState},
      Here layout env state → Here layout env ((lowerBytes part).run state).2 ∧
        Grows state ((lowerBytes part).run state).2 ∧
          ∀ text ∈ ((lowerBytes part).run state).1.values,
          Below ((lowerBytes part).run state).2.next text :=
    fun part _ _ here => here.step (keeps_lowerBytes fab part) (still_lowerBytes part)
  have literal : ∀ (values : List Nat) (state : LowerState), values.all (· ≤ 255) = true →
      Leaves state {values := values.map fieldImmediate} := by
    intro values state small _ text member
    obtain ⟨value, inside, rfl⟩ := List.mem_map.mp member
    have low := List.all_eq_true.mp small value inside
    exact small_immediate _ (by simpa [Nat.lt_succ_iff] using low)
  cases value
  case bytesLiteral values =>
    checked valid
    simp only [lowerBytes]
    exact literal values _ (by simp_all)
  case bytes32Literal values =>
    checked valid
    simp only [lowerBytes]
    exact literal values _ (by simp_all)
  case ref name =>
    checked valid
    simp only [lowerBytes]
    have typed : env.lookup name = some (.bytes length) := by
      cases found : env.lookup name with
      | none => simp [found] at valid
      | some ty =>
        cases same : ty == .bytes length with
        | true => rw [type_bytes same]
        | false => simp [found, same] at valid
    cases found : state.byteAliases.lookup name with
    | none =>
      simp only [StateT.run_bind, StateT.run_get, pure_bind, found]
      exact leaves_empty _
    | some bytes =>
      simp only [StateT.run_bind, StateT.run_get, pure_bind, found]
      exact (here.scope.bytes name length bytes typed found).1
  case disclose span value =>
    simp only [Expr.disclose.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    exact (strings value (by omega) valid here).1
  case copyValue value =>
    simp only [Expr.copyValue.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    obtain ⟨first, _, below⟩ := goBytes value here
    exact fun open_ => small_copies first.traced below
      ((strings value (by omega) valid here).1 open_)
  case reverseBytes value =>
    simp only [lowerBytes]
    exact Flat.leaves (flat_bind fun _ => flat_reverse _ _) state
  case reverseBytes32 value =>
    simp only [lowerBytes]
    exact Flat.leaves (flat_bind fun _ => flat_reverse _ _) state
  case sliceBytes value start stop =>
    simp only [Expr.sliceBytes.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    exact leaves_slice _ start stop (strings value (by omega) valid.2.2.2 here).1
  case concatBytes left right =>
    simp only [Expr.concatBytes.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    obtain ⟨first, _, _⟩ := goBytes left here
    obtain ⟨_, grows, _⟩ := goBytes right first
    exact leaves_concat _ _ ((strings left (by omega) valid.2.2.1 here).1.grows grows)
      (strings right (by omega) valid.2.2.2 first).1
  case toBytes32 value =>
    simp only [Expr.toBytes32.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    cases wide : Native.isWidenedByte value with
    | true =>
      simp only [ite_true]
      intro _ text member
      rcases List.mem_cons.mp member with rfl | other
      · exact widened_small scalars value wide (by omega) valid.2.2 here
      · rw [(List.mem_replicate.mp other).2]
        exact small_zero _
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine Flat.leaves ?_ state
      flat
  case assertE condition body =>
    simp only [Expr.assertE.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    obtain ⟨first, below⟩ := go condition here
    exact (strings body (by omega) valid.2 (first.asserted below)).1
  case letE source name value body =>
    simp only [Expr.letE.sizeOf_spec] at fits
    checked valid
    cases source with
    | bytes length =>
      simp only [lowerBytes]
      obtain ⟨first, _, below⟩ := goBytes value here
      exact (strings body (by omega) valid.2
        (first.byteString name below (strings value (by omega) valid.1 here))).1
    | uint bound =>
      simp only [lowerBytes]
      obtain ⟨first, below⟩ := go value here
      exact (strings body (by omega) valid.2
        (first.scalar name _ (by simp) below (.unsigned
          (fun narrow => scalars value (by omega) narrow valid.1 here)
          fun width some_ fits same =>
            chunks value (by omega) width some_ fits same valid.1 here))).1
    | bool =>
      simp only [lowerBytes]
      obtain ⟨first, below⟩ := go value here
      exact (strings body (by omega) valid.2 (first.scalar name _ (by simp) below
        (.flag (bools value (by omega) valid.1 here)))).1
    | _ =>
      simp only [lowerBytes]
      obtain ⟨first, below⟩ := go value here
      exact (strings body (by omega) valid.2
        (first.scalar name _ (by simp) below (.silent (by simp)))).1
  all_goals
    simp only [lowerBytes]
    refine Flat.leaves ?_ state
    flat

/-- What a commitment lowers after a rejection. -/
local macro "refused_commit " fab:ident : tactic => `(tactic| (
  refine Keeps.bind ((keeps_lowerBytes $fab _).weaken (by simp)) fun first => ?_
  refine Keeps.bind ((keeps_alignedBytes32Value _ _).fewer (by held_names)) fun pair => ?_
  refine Keeps.bind ((keeps_lowerFabHashFields $fab _ _).weaken (by simp)) fun operands => ?_
  exact Keeps.bind ((keeps_persistentHash _ _ _ False.elim).fewer (by held_names))
    fun _ => by keep))

private theorem whole_step (fab : FabLayouts layout) {size : Nat}
    (scalars : Unsigned layout size) (chunks : Chunked layout size)
    (strings : ByteString layout size)
    (bools : Boolean layout size) {length : Nat} (value : Expr (.bytes length))
    (fits : sizeOf value ≤ size + 1) (valid : value.validate caps env = .ok ())
    {state : LowerState} (here : Here layout env state) :
    Whole ((lowerBytes value).run state).2 length ((lowerBytes value).run state).1 := by
  have leaves := leaves_step fab scalars chunks strings bools value fits valid here
  have goBytes : ∀ {length} (part : Expr (.bytes length)) {env : TypeEnv} {state : LowerState},
      Here layout env state → Here layout env ((lowerBytes part).run state).2 ∧
        Grows state ((lowerBytes part).run state).2 ∧
          ∀ text ∈ ((lowerBytes part).run state).1.values,
          Below ((lowerBytes part).run state).2.next text :=
    fun part _ _ here => here.step (keeps_lowerBytes fab part) (still_lowerBytes part)
  have go : ∀ {ty} (part : Expr ty) {env : TypeEnv} {state : LowerState}, Here layout env state →
      Here layout env ((lowerExpr part).run state).2 ∧
        Below ((lowerExpr part).run state).2.next ((lowerExpr part).run state).1 :=
    fun part _ _ here =>
      have step := here.step (keeps_lowerExpr fab part) (still_lowerExpr part)
      ⟨step.1, step.2.2 _ (List.mem_singleton_self _)⟩
  cases value
  case bytesLiteral values =>
    checked valid
    simp only [lowerBytes] at leaves ⊢
    refine whole_leaves rfl (?_ : (values.map fieldImmediate).length = length) leaves
    simp_all
  case bytes32Literal values =>
    checked valid
    simp only [lowerBytes] at leaves ⊢
    refine whole_leaves rfl (?_ : (values.map fieldImmediate).length = 32) leaves
    simp_all
  case ref name =>
    checked valid
    simp only [lowerBytes]
    have typed : env.lookup name = some (.bytes length) := by
      cases found : env.lookup name with
      | none => simp [found] at valid
      | some ty =>
        cases same : ty == .bytes length with
        | true => rw [type_bytes same]
        | false => simp [found, same] at valid
    cases found : state.byteAliases.lookup name with
    | none =>
      simp only [StateT.run_bind, StateT.run_get, pure_bind, found]
      exact .inl (.inl (rejects _ state))
    | some bytes =>
      simp only [StateT.run_bind, StateT.run_get, pure_bind, found]
      exact (here.scope.bytes name length bytes typed found).2
  case disclose span value =>
    simp only [Expr.disclose.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    exact (strings value (by omega) valid here).2
  case copyValue value =>
    simp only [Expr.copyValue.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    obtain ⟨first, _, below⟩ := goBytes value here
    exact whole_copies first.traced below (strings value (by omega) valid here).2
  case reverseBytes value =>
    simp only [Expr.reverseBytes.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    obtain ⟨first, _, below⟩ := goBytes value here
    exact whole_reverse first.traced below (strings value (by omega) valid.2.2 here).2
      (Nat.le_trans valid.2.1 (by decide))
  case reverseBytes32 value =>
    simp only [Expr.reverseBytes32.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    obtain ⟨first, _, below⟩ := goBytes value here
    exact whole_reverse first.traced below (strings value (by omega) valid.2 here).2 (by decide)
  case sliceBytes value start stop =>
    simp only [Expr.sliceBytes.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    obtain ⟨first, _, below⟩ := goBytes value here
    have ordered := valid.2.2.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ordered
    exact whole_slice first.traced below (strings value (by omega) valid.2.2.2 here).2 ordered.1
      ordered.2 (Nat.le_trans valid.2.1 (by decide))
  case concatBytes left right =>
    simp only [Expr.concatBytes.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    obtain ⟨first, _, one⟩ := goBytes left here
    obtain ⟨second, grows, two⟩ := goBytes right first
    exact whole_concat second.traced (fun text member => (List.mem_append.mp member).elim
      (fun held => (one text held).mono grows.next) (two text))
        ((strings left (by omega) valid.2.2.1 here).2.grows grows)
          (strings right (by omega) valid.2.2.2 first).2 (Nat.le_trans valid.2.1 (by decide))
  case toBytes32 value =>
    simp only [Expr.toBytes32.sizeOf_spec] at fits
    simp only [lowerBytes] at leaves ⊢
    cases wide : Native.isWidenedByte value with
    | true =>
      simp only [wide, ite_true] at leaves ⊢
      exact whole_leaves rfl (List.length_cons.trans (by simp) :
        (_ :: List.replicate 31 "0x00").length = 32) leaves
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨first, below⟩ := go value here
      exact whole_toBytes32 first.traced below
  case foreignToBytes value =>
    simp only [lowerBytes]
    obtain ⟨first, below⟩ := go value here
    exact .inl (loose_foreign _ first.traced below)
  case select condition yes no =>
    simp only [Expr.select.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    obtain ⟨first, chosen⟩ := go condition here
    obtain ⟨second, grown, one⟩ := goBytes yes first
    obtain ⟨third, more, two⟩ := second.run (keeps_byteChunks (layout := layout) length _)
      (still_byteChunks _ _) one
    obtain ⟨fourth, last, three⟩ := goBytes no third
    obtain ⟨fifth, final, four⟩ := fourth.run (keeps_byteChunks (layout := layout) length _)
      (still_byteChunks _ _) three
    have left := whole_byteChunks second.traced one
      (strings yes (by omega) valid.2.2.2.2.1 first).2
    have right := whole_byteChunks fourth.traced three
      (strings no (by omega) valid.2.2.2.2.2 third).2
    exact whole_selects fifth.traced ((((chosen.mono grown.next).mono more.next).mono
      last.next).mono final.next) (fun text member => (List.mem_append.mp member).elim
        (fun held => ((two text held).mono last.next).mono final.next) (four text))
          ((left.grows last).grows final) right
  case assertE condition body =>
    simp only [Expr.assertE.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    obtain ⟨first, below⟩ := go condition here
    exact (strings body (by omega) valid.2 (first.asserted below)).2
  case letE source name value body =>
    simp only [Expr.letE.sizeOf_spec] at fits
    checked valid
    cases source with
    | bytes length =>
      simp only [lowerBytes]
      obtain ⟨first, _, below⟩ := goBytes value here
      exact (strings body (by omega) valid.2
        (first.byteString name below (strings value (by omega) valid.1 here))).2
    | uint bound =>
      simp only [lowerBytes]
      obtain ⟨first, below⟩ := go value here
      exact (strings body (by omega) valid.2
        (first.scalar name _ (by simp) below (.unsigned
          (fun narrow => scalars value (by omega) narrow valid.1 here)
          fun width some_ fits same =>
            chunks value (by omega) width some_ fits same valid.1 here))).2
    | bool =>
      simp only [lowerBytes]
      obtain ⟨first, below⟩ := go value here
      exact (strings body (by omega) valid.2 (first.scalar name _ (by simp) below
        (.flag (bools value (by omega) valid.1 here)))).2
    | _ =>
      simp only [lowerBytes]
      obtain ⟨first, below⟩ := go value here
      exact (strings body (by omega) valid.2
        (first.scalar name _ (by simp) below (.silent (by simp)))).2
  case sha256 value =>
    simp only [Expr.sha256.sizeOf_spec] at fits
    checked valid
    simp only [lowerBytes]
    split
    · refine (Gives.bind (keeps_lowerBytes fab value) fun values => ?_) state here.traced (by simp)
      refine Gives.bind ((keeps_alignedBytes32Fields _).fewer (by held_names)) fun pair => ?_
      exact (gives_persistentHash (by rfl)).fewer (by held_names)
    · obtain ⟨first, _, below⟩ := goBytes value here
      exact whole_fixedByteHash first.traced below (by simp)
  case sha512 value | keccak256 value =>
    simp only [lowerBytes]
    obtain ⟨first, _, below⟩ := goBytes value here
    exact whole_fixedByteHash first.traced below (by simp)
  case persistentHash32 value =>
    simp only [lowerBytes]
    refine (Gives.bind (keeps_lowerBytes fab value) fun values => ?_) state here.traced (by simp)
    refine Gives.bind ((keeps_alignedBytes32Value _ _).fewer (by held_names)) fun pair => ?_
    exact (gives_persistentHash (by rfl)).fewer (by held_names)
  case persistentHashVector32 values =>
    simp only [lowerBytes]
    refine (Gives.bind (keeps_lowerBytes32VectorFields fab values) fun operands => ?_) state
      here.traced (by simp)
    split
    · exact (gives_persistentHash (by rfl)).fewer (by held_names)
    · exact (gives_persistentHash (alignment_bytes32Vector _ _)).fewer (by held_names)
  case persistentHashNative value =>
    simp only [lowerBytes]
    refine (Gives.bind (keeps_lowerExpr fab value) fun operand => ?_) state here.traced (by simp)
    exact (gives_persistentHash (by rfl)).fewer (by held_names)
  case persistentHashNativeVector values =>
    simp only [lowerBytes]
    refine (Gives.bind (keeps_lowerNativeVectorFields fab values) fun operands => ?_) state
      here.traced (by simp)
    split
    · exact (gives_persistentHash (by rfl)).fewer (by held_names)
    · exact (gives_persistentHash (alignment_nativeVector _ _)).fewer (by held_names)
  case sha512Fab environment type values =>
    simp only [lowerBytes]
    split
    · exact .inl (.inl (rejects _ state))
    next compiled known =>
    split
    · next fields shaped =>
      simp only [pure_bind]
      refine (Gives.bind (keeps_lowerFabHashFields fab fields values) fun operands => ?_) state
        here.traced (by simp)
      exact (gives_sha512Fab (fab.hash _ _ _ _ _ known shaped)).fewer
        (by held_names)
    · simp only [pure_bind]
      refine Gives.rejected (names := []) ?_ state here.traced (by simp)
      refine Keeps.bind ((keeps_lowerFabHashFields fab [] values).weaken (by simp)) fun _ => ?_
      exact (keeps_sha512Fab _ _ _ False.elim).fewer (by held_names)
  case keccak256Fab environment type values =>
    simp only [lowerBytes]
    split
    · exact .inl (.inl (rejects _ state))
    next compiled known =>
    split
    · next fields shaped =>
      simp only [pure_bind]
      refine (Gives.bind (keeps_lowerFabHashFields fab fields values) fun operands => ?_) state
        here.traced (by simp)
      exact (gives_keccak256Fab (fab.hash _ _ _ _ _ known shaped)).fewer
        (by held_names)
    · simp only [pure_bind]
      refine Gives.rejected (names := []) ?_ state here.traced (by simp)
      refine Keeps.bind ((keeps_lowerFabHashFields fab [] values).weaken (by simp)) fun _ => ?_
      exact (keeps_keccak256Fab _ _ _ False.elim).fewer (by held_names)
  case persistentHashFab environment type values =>
    simp only [lowerBytes]
    split
    · exact .inl (.inl (rejects _ state))
    next compiled known =>
    split
    · next fields shaped =>
      simp only [pure_bind]
      refine (Gives.bind (keeps_lowerFabHashFields fab fields values) fun operands => ?_) state
        here.traced (by simp)
      have same := fab.hash _ _ _ _ _ known shaped
      exact (gives_persistentHash ((alignment_fab _ _).trans same)).fewer (by held_names)
    · simp only [pure_bind]
      refine Gives.rejected (names := []) ?_ state here.traced (by simp)
      refine Keeps.bind ((keeps_lowerFabHashFields fab [] values).weaken (by simp)) fun _ => ?_
      refine Keeps.bind ((keeps_persistentHash _ _ _ False.elim).fewer (by held_names))
        fun _ => by keep
  case persistentCommitFab environment type opening values =>
    simp only [lowerBytes]
    split
    · exact .inl (.inl (rejects _ state))
    next compiled known =>
    split
    · next fields shaped =>
      simp only [pure_bind]
      split
      · refine (Gives.bind (keeps_lowerBytes fab opening) fun first => ?_) state here.traced
          (by simp)
        refine Gives.bind ((keeps_alignedBytes32Value _ _).fewer (by held_names)) fun pair => ?_
        refine Gives.bind ((keeps_lowerFabHashFields fab fields values).weaken (by simp))
          fun operands => ?_
        exact (gives_persistentHash ((alignment_commit _ _).trans
          (fab.commit _ _ _ _ _ known shaped))).fewer (by held_names)
      · refine Gives.rejected (names := []) ?_ state here.traced (by simp)
        refused_commit fab
    · simp only [pure_bind]
      refine Gives.rejected (names := []) ?_ state here.traced (by simp)
      split
      · refused_commit fab
      · refine Keeps.bind (keeps_reject _) fun _ => ?_
        refused_commit fab
  case keccak256Secp256k1Point value =>
    simp only [lowerBytes]
    refine (Gives.bind (keeps_lowerExpr fab value) fun point => ?_) state here.traced (by simp)
    refine Gives.known (fact := fun fields => fields.length = 5) (by keep)
      (fun state => encodePoint_five point state) fun fields five => ?_
    exact (gives_pointDigest five).fewer (by held_names)
  all_goals
    simp only [lowerBytes]
    exact .inl (.inl (rejects _ state))

/-- Tests of zero and one take fewer steps than a gate, so a literal true on one
side of an exclusive or becomes a negation. -/
private theorem bit_xor {left right : Expr .bool} {state : LowerState}
    (one : Here layout env ((lowerExpr left).run state).2)
    (two : Here layout env ((lowerExpr right).run ((lowerExpr left).run state).2).2)
    (first : Below ((lowerExpr right).run ((lowerExpr left).run state).2).2.next
      ((lowerExpr left).run state).1)
    (second : Below ((lowerExpr right).run ((lowerExpr left).run state).2).2.next
      ((lowerExpr right).run ((lowerExpr left).run state).2).1) :
    Bit ((lowerExpr (.boolXor left right)).run state).2
      ((lowerExpr (.boolXor left right)).run state).1 := by
  have both : ∀ text ∈ [((lowerExpr left).run state).1,
      ((lowerExpr right).run ((lowerExpr left).run state).2).1],
      Below ((lowerExpr right).run ((lowerExpr left).run state).2).2.next text := by
    simpa using ⟨first, second⟩
  rw [lowerExpr]
  simp only [StateT.run_bind]
  split
  · exact bit_not two.traced second
  · exact bit_not two.traced first
  · exact bit_gate (by simp) two.traced both

private theorem bool_step (fab : FabLayouts layout) {size : Nat}
    (scalars : Unsigned layout size) (chunks : Chunked layout size)
    (strings : ByteString layout size)
    (bools : Boolean layout size) : Boolean layout (size + 1) := by
  intro caps env value fits valid state here
  have go : ∀ {ty} (part : Expr ty) {env : TypeEnv} {state : LowerState}, Here layout env state →
      Here layout env ((lowerExpr part).run state).2 ∧
        Grows state ((lowerExpr part).run state).2 ∧
        Below ((lowerExpr part).run state).2.next ((lowerExpr part).run state).1 :=
    fun part _ _ here =>
      have step := here.step (keeps_lowerExpr fab part) (still_lowerExpr part)
      ⟨step.1, step.2.1, step.2.2 _ (List.mem_singleton_self _)⟩
  have two : ∀ {left right : Expr .bool}, let first := (lowerExpr left).run state
      let second := (lowerExpr right).run first.2
      Here layout env second.2 ∧ ∀ text ∈ [first.1, second.1], Below second.2.next text :=
    fun {left right} => by
      obtain ⟨first, _, one⟩ := go left here
      obtain ⟨second, grown, two⟩ := go right first
      exact ⟨second, by simpa using ⟨one.mono grown.next, two⟩⟩
  cases value with
  | bool set =>
    simp only [lowerExpr]
    cases set
    · exact .inr .zero
    · exact .inr .one
  | ref name =>
    simp only [Expr.validate, seq_ok] at valid
    simp only [lowerExpr]
    refine (here.scope.values name _ ?_).2.1 rfl
    cases found : env.lookup name with
    | none => simp [found] at valid
    | some ty =>
      cases same : ty == .bool with
      | true => rw [type_bool same]
      | false => simp [found, same] at valid
  | copyValue value =>
    simp only [Expr.copyValue.sizeOf_spec] at fits
    checked valid
    simp only [lowerExpr]
    obtain ⟨middle, _, below⟩ := go value here
    exact bit_copy middle.traced below (bools value (by omega) valid here)
  | disclose span value =>
    simp only [Expr.disclose.sizeOf_spec] at fits
    checked valid
    simp only [lowerExpr]
    exact bools value (by omega) valid here
  | boolAnd left right =>
    simp only [lowerExpr]
    exact bit_gate (by simp) two.1.traced two.2
  | boolOr left right =>
    simp only [lowerExpr]
    exact bit_gate (by simp) two.1.traced two.2
  | boolXor left right =>
    obtain ⟨first, _, one⟩ := go left here
    obtain ⟨second, grown, other⟩ := go right first
    exact bit_xor first second (one.mono grown.next) other
  | @ult m n left right =>
    simp only [lowerExpr]
    let first := (lowerExpr left).run state
    let second := (lowerExpr right).run first.2
    refine .inr (.compared (a := first.1) (b := second.1) (bits := (max m n).log2 + 1)
      ⟨second.2.next, rfl⟩ ?_)
    show _ ∈ (second.2.instructions.push _).toList
    rw [Array.toList_push]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  | @eq ty left right =>
    cases ty with
    | opaqueBytes =>
      simp only [lowerExpr]
      have first := here.step (keeps_lowerOpaqueBytes fab left) (still_lowerOpaqueBytes left)
      have second := first.1.step (keeps_lowerOpaqueBytes fab right) (still_lowerOpaqueBytes right)
      exact bit_test second.1.traced (by simpa using
        ⟨(first.2.2 _ (List.mem_singleton_self _)).mono second.2.1.next,
          second.2.2 _ (List.mem_singleton_self _)⟩)
    | opaqueString =>
      simp only [lowerExpr]
      have first := here.step (keeps_lowerOpaqueString fab left) (still_lowerOpaqueString left)
      have second := first.1.step (keeps_lowerOpaqueString fab right)
        (still_lowerOpaqueString right)
      exact bit_test second.1.traced (by simpa using
        ⟨(first.2.2 _ (List.mem_singleton_self _)).mono second.2.1.next,
          second.2.2 _ (List.mem_singleton_self _)⟩)
    | _ =>
      simp only [lowerExpr]
      obtain ⟨first, _, one⟩ := go left here
      obtain ⟨second, grown, other⟩ := go right first
      exact bit_test second.traced (by simpa using ⟨one.mono grown.next, other⟩)
  | cast _ value =>
    simp only [lowerExpr]
    obtain ⟨first, _, below⟩ := go value here
    obtain ⟨second, _, named⟩ := (keeps_binary (layout := layout) (clean := True) "test_eq"
      ((lowerExpr value).run state).1 "0x00" (by simp)).at _ first.traced (.inr trivial)
        (by simpa using ⟨below, Below.zero _⟩)
    exact bit_not second (named _ (List.mem_singleton_self _))
  | inv value => checked valid
  | fromBytes32 value =>
    checked valid
    exact absurd valid.2.1 (by rintro ((same | same) | same) <;> cases same)
  | fromBytes value =>
    checked valid
    exact absurd valid.1 (by rintro (same | same) <;> cases same)
  | select condition yes no =>
    simp only [Expr.select.sizeOf_spec] at fits
    checked valid
    simp only [lowerExpr]
    obtain ⟨first, _, one⟩ := go condition here
    obtain ⟨second, grown, two⟩ := go yes first
    obtain ⟨third, more, three⟩ := go no second
    have left := bools yes (by omega) valid.2.2.2.2.1 first
    have right := bools no (by omega) valid.2.2.2.2.2 second
    refine bit_select third.traced ?_ (left.grows more) right
    simpa using ⟨(one.mono grown.next).mono more.next, two.mono more.next, three⟩
  | assertE condition body =>
    simp only [Expr.assertE.sizeOf_spec] at fits
    checked valid
    simp only [lowerExpr]
    obtain ⟨first, _, below⟩ := go condition here
    exact bools body (by omega) valid.2 (first.asserted below)
  | @letE source _ name value body =>
    simp only [Expr.letE.sizeOf_spec] at fits
    checked valid
    cases source with
    | bytes length =>
      simp only [lowerExpr]
      have first := here.step (keeps_lowerBytes fab value) (still_lowerBytes value)
      exact bools body (by omega) valid.2
        (first.1.byteString name first.2.2 (strings value (by omega) valid.1 here))
    | uint bound =>
      simp only [lowerExpr]
      obtain ⟨first, _, below⟩ := go value here
      exact bools body (by omega) valid.2
        (first.scalar name _ (by simp) below (.unsigned
          (fun narrow => scalars value (by omega) narrow valid.1 here)
          fun width some_ fits same =>
            chunks value (by omega) width some_ fits same valid.1 here))
    | bool =>
      simp only [lowerExpr]
      obtain ⟨first, _, below⟩ := go value here
      exact bools body (by omega) valid.2 (first.scalar name _ (by simp) below
        (.flag (bools value (by omega) valid.1 here)))
    | opaqueBytes =>
      simp only [lowerExpr]
      have step := here.step (keeps_lowerOpaqueBytes fab value) (still_lowerOpaqueBytes value)
      exact bools body (by omega) valid.2 (step.1.scalar name _ (by simp)
        (step.2.2 _ (List.mem_singleton_self _)) (.silent (by simp)))
    | opaqueString =>
      simp only [lowerExpr]
      have step := here.step (keeps_lowerOpaqueString fab value) (still_lowerOpaqueString value)
      exact bools body (by omega) valid.2 (step.1.scalar name _ (by simp)
        (step.2.2 _ (List.mem_singleton_self _)) (.silent (by simp)))
    | _ =>
      simp only [lowerExpr]
      obtain ⟨first, _, below⟩ := go value here
      exact bools body (by omega) valid.2
        (first.scalar name _ (by simp) below (.silent (by simp)))

private theorem steps (fab : FabLayouts layout) :
    ∀ size, Unsigned layout size ∧ Chunked layout size ∧ ByteString layout size ∧
      Boolean layout size
  | 0 => ⟨fun value fits => by cases value <;> simp at fits,
      fun value fits => by cases value <;> simp at fits,
      fun value fits => by cases value <;> simp at fits,
      fun value fits => by cases value <;> simp at fits⟩
  | size + 1 =>
    have ⟨scalars, chunks, strings, bools⟩ := steps fab size
    ⟨unsigned_step fab scalars chunks strings bools, chunked_step fab scalars chunks strings bools,
      fun value fits valid _ here =>
        ⟨leaves_step fab scalars chunks strings bools value fits valid here,
          whole_step fab scalars chunks strings bools value fits valid here⟩,
      bool_step fab scalars chunks strings bools⟩

/-- An unsigned value whose type holds the values of `width` bytes lowers to a
text that reads one of them. -/
theorem narrow_chunk (fab : FabLayouts layout) {maximum width : Nat} (value : Expr (.uint maximum))
    (some_ : 0 < width) (fits : width ≤ 31) (bound : maximum = 2 ^ (8 * width) - 1)
    (valid : value.validate caps env = .ok ()) {state : LowerState} (here : Here layout env state) :
    Chunk ((lowerExpr value).run state).2 width ((lowerExpr value).run state).1 :=
  (steps fab _).2.1 value (Nat.le_refl _) width some_ fits bound valid here

/-- An unsigned value bounded by 255 lowers to a text that reads a byte. -/
theorem narrow_unsigned (fab : FabLayouts layout) {maximum : Nat} (value : Expr (.uint maximum))
    (narrow : maximum ≤ 255) (valid : value.validate caps env = .ok ()) {state : LowerState}
    (here : Here layout env state) :
    Small ((lowerExpr value).run state).2 ((lowerExpr value).run state).1 :=
  (steps fab _).1 value (Nat.le_refl _) narrow valid here

/-- A lowered byte string holds a byte string of its length. -/
theorem narrow_bytes (fab : FabLayouts layout) {length : Nat} (value : Expr (.bytes length))
    (valid : value.validate caps env = .ok ()) {state : LowerState}
    (here : Here layout env state) :
    Holds ((lowerBytes value).run state).2 length ((lowerBytes value).run state).1 :=
  (steps fab _).2.2.1 value (Nat.le_refl _) valid here

/-- A Boolean lowers to a text that reads zero or one. -/
theorem narrow_bool (fab : FabLayouts layout) (value : Expr .bool)
    (valid : value.validate caps env = .ok ()) {state : LowerState}
    (here : Here layout env state) :
    Bit ((lowerExpr value).run state).2 ((lowerExpr value).run state).1 :=
  (steps fab _).2.2.2 value (Nat.le_refl _) valid here

end Narrow

end Noctium.Verification.ReuseNarrow
