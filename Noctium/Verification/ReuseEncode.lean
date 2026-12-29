import Noctium.Verification.ReuseShared

/-! Encodings with several results, selects and the helpers built from them. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers

open Noctium.Backend.Zkir.Internal (rejectLowering encodeFreshOutputs encodeCachedOutputs lowerPointCoordinates
  lowerForeignConstant encodeForeign assertEqual assertForeignNonzero
  lowerForeignUnary lowerForeignBinary selectOperands scalePackedBytes packBytesRecAux
  packBytesRec packBytes encodeBytes32 encodeByte lowerToBytes32Bytes lowerToBytes32
  bytes32Chunks lowerBytesFromChunks byteChunks lowerFixedBytesFromChunks encodeFixedBytes
  lowerForeignToBytes lowerForeignFromBytes lowerFixedReverse lowerFixedSlice lowerFixedConcat
  lowerByteAtFromBytes lowerFixedByteAt lowerRawFixedByteAt lowerReversedBytes32ByteAt
  nativeTypeName lowerFromBytes32 lowerFromBytes alignedBytes32Fields alignedBytes32Value)

variable {layout : String → Json} {a b c a' b' c' : String}
  {context : Pairs → LowerState → Prop} {start : LowerState → Prop}

/-- A fact the context gives now, whatever the pairs. -/
theorem Twin.given [Alike α] {fact : Prop} {first second : StateM LowerState α}
    (known : ∀ pairs state, context pairs state → fact)
    (twin : fact → Twin layout start context first second) :
    Twin layout start context first second := fun one two pairs begins traced matched holds =>
  twin (known _ _ (holds pairs one (List.Subset.refl _) (.refl _))) one two pairs begins traced
    matched holds

abbrev Operand (first second : ByteOperands) (pairs : Pairs) (_ : LowerState) : Prop :=
  LinkedBytes pairs first second

@[twin_rule] theorem twin_encodeForeign (kind : Foreign.Kind) : Twin layout Anywhere (One a a')
    (encodeForeign kind a) (ReuseFree.encodeForeign kind a') := by
  have named : family ("encode_foreign:" ++ kind.nativeName) = "encode_foreign" ∧
      detail ("encode_foreign:" ++ kind.nativeName) = kind.nativeName :=
    tagged kind.nativeName "encode_foreign" (by decide)
  have grouped : ∀ value, Grouped layout ("encode_foreign:" ++ kind.nativeName) "encode" "input"
      (toJson value) [value] kind.encodedFieldCount := fun value index _ => by
    have group := tagged_group (operands := [value]) (index := index) (rest := kind.nativeName)
      (name := "encode_foreign:" ++ kind.nativeName) (stem := "encode_foreign") (by rfl) (by decide)
    refine ⟨group.1, group.2, ?_, fun outs => encodeForeign_row layout value outs _ index⟩
    simp only [width, named.1, named.2, foreignWidth_kind]
  refine Twin.grouped (by cases kind with | base c | scalar c | point c => cases c <;> decide)
    (grouped a) (grouped a') (fun _ => rfl) (fun _ => rfl) (keeps_encodeForeign kind a) (fun pairs state held =>
      ⟨by links, fun more subset => by links⟩) ?_
  rw [named.1]
  decide

theorem bytes32_grouped (value : String) : Grouped layout "encode_bytes32" "bytes_into_natives"
    "bytes" (toJson value) [value] 2 := by
  intro index inside
  have named : family "encode_bytes32" = "encode_bytes32" := by decide
  have group := group_key (key := ("encode_bytes32", [value], some index)) named (by decide) rfl
  refine ⟨group.1, group.2, ?_, fun outs => encodeBytes32_row layout value outs index⟩
  simp only [width, named]

@[twin_rule] theorem twin_encodeBytes32 : Twin layout Anywhere (One a a')
    (encodeBytes32 a) (ReuseFree.encodeBytes32 a') := by
  rw [encodeBytes32_shape, ReuseFree.encodeBytes32_shape]
  refine Twin.bind (?_ : Twin layout Anywhere _ (encodeCachedOutputs
      (.bytesIntoNatives a) ((List.range 2).map fun index => ("encode_bytes32", [a], some index)))
    (ReuseFree.encodeCachedOutputs (.bytesIntoNatives a')
      ((List.range 2).map fun index => ("encode_bytes32", [a'], some index)))) fun _ _ => by twin
  refine Twin.grouped (by decide) (bytes32_grouped a) (bytes32_grouped a')
    (fun _ => rfl) (fun _ => rfl) ?_
    (fun pairs state held => ⟨by links, fun more subset => by links⟩) (by decide)
  refine keeps_group _ "bytes_into_natives" "bytes" (toJson a) _ (fun _ => rfl)
    (fun index inside => ?_) (by simp [fieldTexts, texts_string])
  simp only [List.getElem_map, List.getElem_range]
  have facts := bytes32_grouped (layout := layout) a index (by simpa using inside)
  exact ⟨facts.1, facts.2.1, facts.2.2.2⟩

@[twin_rule] theorem twin_encodeFixedBytes (length : Nat) : Twin layout Anywhere (One a a')
    (encodeFixedBytes length a) (ReuseFree.encodeFixedBytes length a') := by
  unfold encodeFixedBytes ReuseFree.encodeFixedBytes
  split
  · twin
  refine Twin.bind (?_ : Twin layout Anywhere _ _ _) fun _ _ => by twin
  by_cases empty : bytesChunkCount length = 0
  · rw [empty]
    simp only [List.range_zero, List.map_nil]
    exact Twin.pure (first := ([] : List String)) (second := []) fun _ _ _ => .nil
  have named : family ("encode_bytes:" ++ toString length) = "encode_bytes" ∧
      detail ("encode_bytes:" ++ toString length) = toString length :=
    tagged (toString length) "encode_bytes" (by decide)
  have grouped : ∀ value, Grouped layout ("encode_bytes:" ++ toString length)
      "bytes_into_natives" "bytes" (toJson value) [value] (bytesChunkCount length) :=
    fun value index _ => by
      have group := tagged_group (operands := [value]) (index := index) (rest := toString length)
        (name := "encode_bytes:" ++ toString length) (stem := "encode_bytes") (by rfl) (by decide)
      refine ⟨group.1, group.2, ?_, fun outs => encodeBytes_row layout value outs length index⟩
      simp only [width, named.1, named.2, toNat_toString, Option.getD_some]
  refine Twin.grouped (by omega) (grouped a) (grouped a') (fun _ => rfl) (fun _ => rfl) ?_ (fun pairs state held =>
      ⟨by links, fun more subset => by links⟩) (by rw [named.1]; decide)
  refine keeps_group _ "bytes_into_natives" "bytes" (toJson a) _ (fun _ => rfl)
    (fun index inside => ?_) fun text member => by
    change text ∈ [a] ++ [] at member
    simpa using member
  simp only [List.getElem_map, List.getElem_range]
  have facts := grouped a index (by simpa using inside)
  exact ⟨facts.1, facts.2.1, facts.2.2.2⟩

theorem second_unique : ∀ {pairs : Pairs}, (pairs.map Prod.snd).Nodup → ∀ {first second},
    first ∈ pairs → second ∈ pairs → first.2 = second.2 → first = second
  | [], _, _, _, member, _, _ => nomatch member
  | head :: rest, nodup, first, second, one, two, same => by
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp one with one | one <;> rcases List.mem_cons.mp two with two | two
    · rw [one, two]
    · exact absurd (List.mem_map.mpr ⟨second, two, by rw [← same, one]⟩) nodup.1
    · exact absurd (List.mem_map.mpr ⟨first, one, by rw [same, two]⟩) nodup.1
    · exact second_unique nodup.2 one two same

theorem twin_selectRow (different : b ≠ c) : Twin layout Anywhere
    (fun pairs _ => Linked pairs a a' ∧ Linked pairs b b' ∧ Linked pairs c c')
    (cachedRow ("cond_select", [a, b, c], none) fun out => .select a b c out)
    (ReuseFree.cachedRow ("cond_select", [a', b', c'], none) fun out => .select a' b' c' out) := by
  plain_twin "cond_select"
  · exact select_shape _ _ _ different ▸ keeps_select a b c
  all_goals exact fun _ out => select_row layout _ _ _ out

/-- A select between two texts with equal names returns that name, so the side
without reuse repeats a value it already has. This needs a selecting bit of zero
or one. -/
@[twin_rule] theorem twin_select : Twin layout Anywhere (fun pairs state =>
      Linked pairs a a' ∧ Linked pairs b b' ∧ Linked pairs c c' ∧
        (Rejected state ∨ BitText state.instructions.toList a))
    (selectOperands a b c) (ReuseFree.selectOperands a' b' c') := by
  intro one two pairs begins traced matched holds
  obtain ⟨bit, yes, no, known⟩ := holds pairs one (List.Subset.refl _) (.refl _)
  by_cases same : b = c
  · subst same
    have run : (selectOperands a b b).run one = (b, one) := by
      simp only [selectOperands, beq_self_eq_true, ite_true]
      rfl
    rw [run]
    by_cases equal : b' = c'
    · subst equal
      have other : (ReuseFree.selectOperands a' b' b').run two = (b', two) := by
        simp only [ReuseFree.selectOperands, beq_self_eq_true, ite_true]
        rfl
      rw [other]
      exact ⟨pairs, List.Subset.refl _, traced, .refl _, matched, yes⟩
    · have allocated : ∃ index < one.next, b = freshName index := by
        rcases yes with ⟨rfl, plain⟩ | ⟨pair, member, rfl, rfl⟩
        · exact absurd (no.fixed (.inl plain)) equal
        · exact ⟨_, matched.left pair member, rfl⟩
      obtain ⟨index, below, rfl⟩ := allocated
      rw [ReuseFree.select_shape _ _ _ equal, freeRow_run]
      have here : (index, two.next) ∈ [(index, two.next)] ++ pairs := by simp
      refine ⟨[(index, two.next)] ++ pairs, List.subset_append_right _ _, traced, .refl _,
        matched.copied (row := .row (.select a' b' c' (freshName two.next)))
          (by simpa using below) (by simp) (Nat.le_succ _) (by simp)
          (fun name shown => ?_) ?_ ?_ (known.imp id fun text evaluate lawful left right accepted
            fits => ?_) _ _, .fresh here⟩
      · have shown := mentions_instruction shown
        simp only [Noctium.Zkir.Row.fields, fieldTexts, List.flatMap_cons, List.flatMap_nil,
          texts_string] at shown
        simp at shown
        rcases shown with rfl | rfl | rfl | rfl
        · exact (bit.below matched).2.mono (Nat.le_succ _)
        · exact (yes.below matched).2.mono (Nat.le_succ _)
        · exact (no.below matched).2.mono (Nat.le_succ _)
        · exact Below.fresh (Nat.lt_succ_self _)
      · exact ((selectBody_plain a' b' c').unobserved [_])
      · exact (selectBody_plain a' b' c').outputs [_]
      · have value : readText right b' = some (left (freshName index)) := by
          rw [← fits.read yes, readText_fresh]
        have other : readText right c' = some (left (freshName index)) := by
          rw [← fits.read no, readText_fresh]
        have chosen : ∃ held, (held = Value.native 0 ∨ held = .native 1) ∧
            readText right a' = some held := by
          rw [← fits.read bit]
          exact (text.reads lawful.toBitRules accepted).elim (fun read => ⟨_, .inl rfl, read⟩)
            fun read => ⟨_, .inr rfl, read⟩
        obtain ⟨held, bits, read⟩ := chosen
        rw [show some (List.map (fun pair => left (freshName pair.1)) [(index, two.next)]) =
          some [left (freshName index)] from rfl, ← lawful.pick held _ bits]
        congr 1
        simp [Emitted.write, Noctium.Zkir.Row.write, Noctium.Zkir.Row.name,
          Noctium.Zkir.Row.fields, operands, readField, instruction, field_mkObj, texts_string,
          ReuseRuns.reads_one.mpr read, ReuseRuns.reads_one.mpr value,
          ReuseRuns.reads_one.mpr other]
  · have different : b' ≠ c' := by
      intro equal
      subst equal
      rcases yes with ⟨rfl, plain⟩ | ⟨pair, member, rfl, rfl⟩
      · exact same (no.fixed (.inr plain)).symm
      · rcases no with ⟨rfl, plain⟩ | ⟨other, inside, rfl, second⟩
        · exact plain ⟨_, rfl⟩
        · have pairs_same : pair = other := second_unique matched.single member inside
            (fresh_same second)
          exact same (by rw [pairs_same])
    rw [select_shape _ _ _ same, ReuseFree.select_shape _ _ _ different]
    have rule := twin_selectRow (layout := layout) (a := a) (b := b) (c := c) (a' := a')
      (b' := b') (c' := c') same
    exact rule one two pairs begins traced matched fun more later subset grows =>
      have ⟨one, two, three, _⟩ := holds more later subset grows
      ⟨one, two, three⟩

/-- One step per pair of items. -/
theorem Twin.mapPairs {step : α → StateM LowerState String} {other : β → StateM LowerState String}
    (zipped : List (α × β))
    (steps : ∀ pair ∈ zipped, Twin layout Anywhere context (step pair.1) (other pair.2)) :
    Twin layout Anywhere context ((zipped.map Prod.fst).mapM step)
      ((zipped.map Prod.snd).mapM other) := by
  induction zipped generalizing context with
  | nil =>
    simp only [List.map_nil, List.mapM_nil]
    exact Twin.pure (first := ([] : List String)) (second := []) fun _ _ _ => .nil
  | cons pair rest ih =>
    simp only [List.map_cons, List.mapM_cons]
    refine Twin.bind (steps pair (by simp)) fun first second => Twin.bind
      ((ih fun item member => steps item (List.mem_cons_of_mem _ member)).weaken
        fun _ _ held => held.2) fun _ _ => Twin.pure ?_
    links

theorem Twin.mapSame {step other : α → StateM LowerState String} (items : List α)
    (steps : ∀ item ∈ items, Twin layout Anywhere context (step item) (other item)) :
    Twin layout Anywhere context (items.mapM step) (items.mapM other) := by
  have twin := Twin.mapPairs (layout := layout) (context := context) (step := step)
    (other := other) (items.map fun item => (item, item)) (by simpa using steps)
  simpa [Function.comp_def] using twin

theorem Twin.forPairs {step : α → PUnit → StateM LowerState (ForInStep PUnit)}
    {other : β → PUnit → StateM LowerState (ForInStep PUnit)} (zipped : List (α × β))
    (steps : ∀ pair ∈ zipped, Twin layout Anywhere context (step pair.1 ⟨⟩) (other pair.2 ⟨⟩)) :
    Twin layout Anywhere context (forIn (zipped.map Prod.fst) ⟨⟩ step)
      (forIn (zipped.map Prod.snd) ⟨⟩ other) := by
  induction zipped generalizing context with
  | nil => exact Twin.pure fun _ _ _ => trivial
  | cons pair rest ih =>
    simp only [List.map_cons, List.forIn_cons]
    refine Twin.bind (steps pair (by simp)) fun first second => ?_
    have later := (ih fun item member => steps item (List.mem_cons_of_mem _ member)).weaken
      (context := fun pairs state => alike pairs first second ∧ context pairs state)
      fun _ _ held => held.2
    cases first <;> cases second
    · exact Twin.pure fun _ _ _ => trivial
    · exact Twin.given (fact := False) (fun _ _ held => held.1) (·.elim)
    · exact Twin.given (fact := False) (fun _ _ held => held.1) (·.elim)
    · exact later

theorem linked_zero {pairs : Pairs} (linked : Linked pairs a a') :
    (a' == "0x00") = (a == "0x00") := by
  have plain : ¬ Named "0x00" := not_named Below.zero
  by_cases here : a = "0x00"
  · rw [← linked.fixed (.inl (here ▸ plain))]
  · have other : a' ≠ "0x00" := fun same => here (linked.fixed (.inr (same ▸ plain)) ▸ same)
    rw [beq_eq_false_iff_ne.mpr other, beq_eq_false_iff_ne.mpr here]

@[twin_rule] theorem twin_scale (zeros : Nat) : Twin layout Anywhere (One a a')
    (scalePackedBytes zeros a) (ReuseFree.scalePackedBytes zeros a') := by
  refine Twin.given (fun _ _ held => linked_zero held) fun same => ?_
  unfold scalePackedBytes ReuseFree.scalePackedBytes
  rw [same]
  twin

theorem twin_packRec (zipped : List (String × String)) : ∀ zeros, Twin layout Anywhere
    (fun pairs _ => ∀ pair ∈ zipped, Linked pairs pair.1 pair.2)
    (packBytesRecAux zeros (zipped.map Prod.fst))
    (ReuseFree.packBytesRecAux zeros (zipped.map Prod.snd)) := by
  induction zipped with
  | nil =>
    intro zeros
    simp only [List.map_nil, packBytesRecAux, ReuseFree.packBytesRecAux]
    twin
  | cons pair rest ih =>
    intro zeros
    refine Twin.given (fun _ _ held => linked_zero (held pair (by simp))) fun same => ?_
    simp only [List.map_cons, packBytesRecAux, ReuseFree.packBytesRecAux, same]
    have tail : ∀ zeros, Twin layout Anywhere
        (fun pairs _ => ∀ found ∈ pair :: rest, Linked pairs found.1 found.2)
        (packBytesRecAux zeros (rest.map Prod.fst))
        (ReuseFree.packBytesRecAux zeros (rest.map Prod.snd)) := fun zeros =>
      (ih zeros).weaken fun _ _ held found member => held found (List.mem_cons_of_mem _ member)
    split
    · exact tail _
    · refine Twin.bind (tail 0) fun suffix other => ?_
      refine Twin.given (fun _ _ held => linked_zero held.1) fun ends => ?_
      rw [ends]
      refine Twin.weaken (needed := Two suffix other pair.1 pair.2) ?_ fun _ _ held =>
        ⟨held.1, held.2 pair (by simp)⟩
      split <;> twin

theorem linked_zip : ∀ {pairs : Pairs} {first second : List String},
    Each (Linked pairs) first second → ∀ pair ∈ first.zip second, Linked pairs pair.1 pair.2
  | _, _, _, .nil, _, member => nomatch member
  | _, _, _, .cons head tail, pair, member => by
    rcases List.mem_cons.mp member with rfl | member
    · exact head
    · exact linked_zip tail pair member

theorem linked_zeros {pairs : Pairs} {first second : List String}
    (linked : Each (Linked pairs) first second) :
    (second.all fun byte => byte == "0x00") = first.all fun byte => byte == "0x00" := by
  induction linked with
  | nil => rfl
  | cons head _ ih => rw [List.all_cons, List.all_cons, ih, linked_zero head]

@[twin_rule] theorem twin_packBytes (first second : List String) :
    Twin layout Anywhere (Many first second) (packBytes first) (ReuseFree.packBytes second) := by
  refine Twin.given (fun _ _ held => And.intro (Each.length held) (linked_zeros held))
    fun ⟨length, zeros⟩ => ?_
  unfold packBytes ReuseFree.packBytes packBytesRec ReuseFree.packBytesRec
  rw [zeros]
  split
  · twin
  · have twin := twin_packRec (layout := layout) (first.zip second) 0
    rw [List.map_fst_zip (by omega), List.map_snd_zip (by omega)] at twin
    exact twin.weaken fun _ _ held => linked_zip held

/-- Compare the lengths of two paired lists once, before the first step. -/
macro "same_length " length:ident first:term:max second:term:max : tactic => `(tactic| (
  refine Twin.given (fact := List.length $second = List.length $first) (fun _ _ held => by
    open_links
    exact (Each.length (by assumption)).symm) fun $length => ?_))

@[twin_rule] theorem twin_bytes32Chunks (first second : List String) :
    Twin layout Anywhere (Many first second) (bytes32Chunks first)
      (ReuseFree.bytes32Chunks second) := by
  same_length count first second
  unfold bytes32Chunks ReuseFree.bytes32Chunks
  rw [count]
  twin

@[twin_rule] theorem twin_alignedFields (first second : List String) :
    Twin layout Anywhere (Many first second) (alignedBytes32Fields first)
      (ReuseFree.alignedBytes32Fields second) := by
  same_length count first second
  unfold alignedBytes32Fields ReuseFree.alignedBytes32Fields
  rw [count]
  twin

@[twin_rule] theorem twin_alignedValue (source : Expr (.bytes 32)) (first second : List String) :
    Twin layout Anywhere (Many first second) (alignedBytes32Value source first)
      (ReuseFree.alignedBytes32Value source second) := by
  unfold alignedBytes32Value ReuseFree.alignedBytes32Value
  twin

@[twin_rule] theorem twin_toBytes32 : Twin layout Anywhere (One a a')
    (lowerToBytes32 a) (ReuseFree.lowerToBytes32 a') := by
  unfold lowerToBytes32 ReuseFree.lowerToBytes32
  twin

@[twin_rule] theorem twin_assertEqual : Twin layout Anywhere (Two a a' b b')
    (assertEqual a b) (ReuseFree.assertEqual a' b') := by
  unfold assertEqual ReuseFree.assertEqual
  twin

@[twin_rule] theorem twin_assertNonzero (kind : Foreign.Kind) : Twin layout Anywhere (One a a')
    (assertForeignNonzero kind a) (ReuseFree.assertForeignNonzero kind a') := by
  unfold assertForeignNonzero ReuseFree.assertForeignNonzero
  twin

theorem linked_window {pairs : Pairs} {first second : List String}
    (linked : Each (Linked pairs) first second) (from_ count : Nat) :
    Each (Linked pairs) ((first.drop from_).take count) ((second.drop from_).take count) :=
  (linked.drop _).take _

@[twin_rule] theorem twin_byteChunks (length : Nat) (first second : ByteOperands) :
    Twin layout Anywhere (Operand first second) (byteChunks length first)
      (ReuseFree.byteChunks length second) := by
  refine Twin.given (fun _ _ held => And.intro held.1 held.2.length) fun ⟨packed, count⟩ => ?_
  unfold byteChunks ReuseFree.byteChunks
  rw [← packed, ← count]
  split
  · twin
  split
  · twin
  · exact Twin.mapSame _ fun index _ => (twin_packBytes _ _).weaken fun _ _ held =>
      linked_window held.2 _ _

@[twin_rule] theorem twin_foreignToBytes (kind : Foreign.Kind) : Twin layout Anywhere (One a a')
    (lowerForeignToBytes kind a) (ReuseFree.lowerForeignToBytes kind a') := by
  rw [foreignToBytes_shape, ReuseFree.foreignToBytes_shape]
  twin

@[twin_rule] theorem twin_byteAt (index : Nat) : Twin layout Anywhere (One a a')
    (lowerByteAtFromBytes index a) (ReuseFree.lowerByteAtFromBytes index a') := by
  rw [byteAt_shape, ReuseFree.byteAt_shape]
  twin

@[twin_rule] theorem twin_rawByteAt (length index : Nat) : Twin layout Anywhere (One a a')
    (lowerRawFixedByteAt length index a) (ReuseFree.lowerRawFixedByteAt length index a') := by
  unfold lowerRawFixedByteAt ReuseFree.lowerRawFixedByteAt
  twin

variable {first second third fourth : ByteOperands}

theorem operand_shape {pairs : Pairs} {state : LowerState}
    (held : Operand first second pairs state) :
    second.packed = first.packed ∧ second.values.length = first.values.length :=
  ⟨held.1.symm, held.2.length.symm⟩

@[twin_rule] theorem twin_fixedByteAt (length index : Nat) :
    Twin layout Anywhere (Operand first second) (lowerFixedByteAt length index first)
      (ReuseFree.lowerFixedByteAt length index second) := by
  refine Twin.given (fun _ _ held => operand_shape held) fun ⟨packed, count⟩ => ?_
  unfold lowerFixedByteAt ReuseFree.lowerFixedByteAt
  rw [packed, count]
  twin

@[twin_rule] theorem twin_reversedByteAt (index : Nat) :
    Twin layout Anywhere (Operand first second) (lowerReversedBytes32ByteAt index first)
      (ReuseFree.lowerReversedBytes32ByteAt index second) := by
  unfold lowerReversedBytes32ByteAt ReuseFree.lowerReversedBytes32ByteAt
  twin

@[twin_rule] theorem twin_fixedReverse (length : Nat) :
    Twin layout Anywhere (Operand first second) (lowerFixedReverse length first)
      (ReuseFree.lowerFixedReverse length second) := by
  by_cases empty : length = 0
  · subst empty
    have one : lowerFixedReverse 0 first = pure {values := []} := rfl
    have two : ReuseFree.lowerFixedReverse 0 second = pure {values := []} := rfl
    rw [one, two]
    twin
  · rw [reverse_shape _ _ empty, ReuseFree.reverse_shape _ _ empty]
    twin

@[twin_rule] theorem twin_fixedSlice (length from_ end_ : Nat) :
    Twin layout Anywhere (Operand first second) (lowerFixedSlice length from_ end_ first)
      (ReuseFree.lowerFixedSlice length from_ end_ second) := by
  refine Twin.given (fun _ _ held => operand_shape held) fun ⟨packed, count⟩ => ?_
  by_cases inside : (from_ < end_ ∧ end_ ≤ length) ∧ first.packed = true
  · rw [slice_shape _ _ _ _ inside.1 inside.2,
      ReuseFree.slice_shape _ _ _ _ inside.1 (packed.trans inside.2)]
    twin
  · unfold lowerFixedSlice ReuseFree.lowerFixedSlice
    rw [packed, count]
    split
    · twin
    split
    · twin
    split
    · twin
    · next bounds different spread =>
      simp at bounds different spread
      exact absurd ⟨⟨by omega, by omega⟩, spread⟩ inside

@[twin_rule] theorem twin_fixedConcat (left right : Nat) : Twin layout Anywhere
    (fun pairs _ => LinkedBytes pairs first second ∧ LinkedBytes pairs third fourth)
    (lowerFixedConcat left right first third)
    (ReuseFree.lowerFixedConcat left right second fourth) := by
  refine Twin.given (fun _ state held => And.intro (operand_shape (state := state) held.1)
    (operand_shape (state := state) held.2)) fun ⟨⟨packed, count⟩, packs, counts⟩ => ?_
  by_cases general : left ≠ 0 ∧ right ≠ 0 ∧
      (first.packed = true ∨ third.packed = true) ∧ left % 31 ≠ 0
  · rw [concat_shape _ _ _ _ general.1 general.2.1 general.2.2.1 general.2.2.2,
      ReuseFree.concat_shape _ _ _ _ general.1 general.2.1 (by rw [packed, packs]
                                                               exact general.2.2.1)
        general.2.2.2]
    twin
  · unfold lowerFixedConcat ReuseFree.lowerFixedConcat
    rw [packed, count, packs, counts]
    split
    · twin
    split
    · twin
    split
    · twin
    split
    · twin
    · next h₁ h₂ h₃ h₄ =>
      simp at h₁ h₂ h₃ h₄
      exact absurd ⟨h₁, h₂, by grind, h₄⟩ general

@[twin_rule] theorem twin_foreignBinary (op : Foreign.BinaryOp) :
    Twin layout Anywhere (Two a a' b b') (lowerForeignBinary op a b)
      (ReuseFree.lowerForeignBinary op a' b') := by
  cases op with
  | add | sub | mul => simp only [lowerForeignBinary, ReuseFree.lowerForeignBinary]; twin
  | ecMul curve =>
    rw [foreignMul_shape, ReuseFree.foreignMul_shape]
    twin
  | fromCoordinates curve =>
    rw [foreignPoint_shape, ReuseFree.foreignPoint_shape]
    twin

@[twin_rule] theorem twin_foreignUnary (op : Foreign.UnaryOp) :
    Twin layout Anywhere (One a a') (lowerForeignUnary op a)
      (ReuseFree.lowerForeignUnary op a') := by
  cases op with
  | neg | inv => simp only [lowerForeignUnary, ReuseFree.lowerForeignUnary]; twin
  | x curve | y curve =>
    simp only [lowerForeignUnary, ReuseFree.lowerForeignUnary]
    generalize Noctium.Backend.Native.coordinateExtractionRequiresNonidentity curve = needed
    cases needed <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> twin
  | mulGenerator curve =>
    rw [foreignGenerator_shape, ReuseFree.foreignGenerator_shape]
    twin

end Noctium.Verification.ReuseTwin
