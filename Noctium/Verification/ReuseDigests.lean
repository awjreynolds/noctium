import Noctium.Verification.ReuseEncode

/-! Hashes, byte decodings and range checks, with reuse and without. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers

open Noctium.Backend.Zkir.Internal (rejectLowering selectOperands encodeBytes32Fresh lowerPersistentHashFresh
  encodeBytes32 lowerPersistentHash lowerToBytes32 bytes32Chunks lowerBytesFromChunks byteChunks
  lowerFixedBytesFromChunks encodeFixedBytes lowerAlignedDigestFresh lowerAlignedDigest
  lowerFixedByteHash lowerForeignToBytes lowerForeignFromBytes nativeTypeName lowerFromBytes32
  lowerFromBytes bytes32Alignment nativeFieldAlignment bytes32VectorAlignment
  nativeFieldVectorAlignment assertEqual lowerForeignConstant lowerJubjubScalarFromNative)

variable {layout : String → Json} {a b c a' b' c' : String} {first second : ByteOperands}
  {context : Pairs → LowerState → Prop} {start : LowerState → Prop}

/-- Run two steps in turn and keep a fact about the first result. -/
theorem Twin.bindFact [Alike α] [Alike β] {head other : StateM LowerState α}
    {next rest : α → StateM LowerState β} {fact : α → LowerState → Prop}
    (twin : Twin layout start context head other)
    (stays : ∀ state, start state → Traced layout (head.run state).2 →
      Grows state (head.run state).2 → start (head.run state).2)
    (learnt : ∀ state, start state → fact (head.run state).1 (head.run state).2)
    (keeps : ∀ value before after, fact value before → Grows before after → fact value after)
    (tail : ∀ value paired, Twin layout start
      (fun pairs state => alike pairs value paired ∧ fact value state ∧ context pairs state)
        (next value) (rest paired)) :
    Twin layout start context (head >>= next) (other >>= rest) := by
  intro one two pairs begins traced matched holds
  obtain ⟨more, subset, middle, grows, still, paired⟩ := twin one two pairs begins traced matched
    holds
  obtain ⟨last, wider, final, onward, done, result⟩ :=
    tail _ _ _ _ more (stays _ begins middle grows)
    middle still fun last later inside after => ⟨Alike.mono paired inside,
      keeps _ _ _ (learnt one begins) after,
      holds last later (List.Subset.trans subset inside) (grows.trans after)⟩
  exact ⟨last, List.Subset.trans subset wider, final, grows.trans onward, done, result⟩

/-- Both operations written another way. -/
theorem Twin.shaped [Alike α] {one other two again : StateM LowerState α} (first : one = other)
    (second : two = again) (twin : Twin layout start context other again) :
    Twin layout start context one two := first ▸ second ▸ twin

/-- Paired operands of a hash whose shape meets `clean`. -/
abbrev Hashed (clean : Prop) (operands others : List String) (pairs : Pairs)
    (state : LowerState) : Prop :=
  Each (Linked pairs) operands others ∧ (Rejected state ∨ clean)

/-- The row of one hash. Its alignment is read back from the key only when the
operands have the shape `clean` states. -/
theorem twin_digestRow {clean : Prop} {algorithm name : String} {number : Option Nat}
    (known : algorithm ∈ ["persistent_hash", "sha512", "keccak256"])
    {alignment : Json} {operands others : List String}
    (single : compound (name, operands, number) = false ∧ position (name, operands, number) = 0)
    (lone : width (name, operands, number) = 1) (ordinary : family name ≠ "load_constant")
    (reads : clean → ∀ out, keyRow layout (name, operands, number) [out] = instruction algorithm
      [("alignment", alignment), ("inputs", toJson operands), ("output", toJson out)])
    (again : clean → ∀ out, keyRow layout (name, others, number) [out] = instruction algorithm
      [("alignment", alignment), ("inputs", toJson others), ("output", toJson out)]) :
    Twin layout Anywhere (Hashed clean operands others)
      (cachedRow (name, operands, number) fun out => instruction algorithm
        [("alignment", alignment), ("inputs", toJson operands), ("output", toJson out)])
      (ReuseFree.cachedRow (name, others, number) fun out => instruction algorithm
        [("alignment", alignment), ("inputs", toJson others), ("output", toJson out)]) := by
  refine Twin.cached (clean := clean) single lone (keeps_keyRow single.1 single.2 reads
    ?_) reads again (fun pairs state held => ⟨held.2, fun _ named => absurd named ordinary, held.1,
      fun more subset out other fresh => by links⟩) ?_
  · intro out name member
    have shown := mentions_instruction member
    simp [fieldTexts, texts_string, texts_list] at shown
    grind
  · intro out
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl <;> plain_row

theorem twin_alignedDigest {clean : Prop} {algorithm name : String} {number : Option Nat}
    (known : algorithm ∈ ["persistent_hash", "sha512", "keccak256"]) (length : Nat)
    {alignment : Json} {operands others : List String}
    (single : compound (name, operands, number) = false ∧ position (name, operands, number) = 0)
    (lone : width (name, operands, number) = 1) (ordinary : family name ≠ "load_constant")
    (reads : clean → ∀ out, keyRow layout (name, operands, number) [out] = instruction algorithm
      [("alignment", alignment), ("inputs", toJson operands), ("output", toJson out)])
    (again : clean → ∀ out, keyRow layout (name, others, number) [out] = instruction algorithm
      [("alignment", alignment), ("inputs", toJson others), ("output", toJson out)]) :
    Twin layout Anywhere (Hashed clean operands others)
      (lowerAlignedDigest algorithm length alignment operands (name, operands, number))
      (ReuseFree.lowerAlignedDigest algorithm length alignment others (name, others, number)) := by
  rw [alignedDigest_shape, ReuseFree.alignedDigest_shape]
  exact Twin.bind (twin_digestRow known single lone ordinary reads again) fun _ _ => by twin

theorem digest_width (algorithm : String)
    (known : algorithm ∈ ["persistent_hash", "sha512", "keccak256"]) (operands : List String)
    (number : Option Nat) : width (algorithm, operands, number) = 1 ∧
      family algorithm ≠ "load_constant" := by
  revert known algorithm
  simp only [width]
  decide

@[twin_rule] theorem twin_fixedByteHash (algorithm : String) (length outputLength : Nat)
    (known : algorithm ∈ ["persistent_hash", "sha512", "keccak256"]) :
    Twin layout Anywhere (Operand first second)
      (lowerFixedByteHash algorithm length outputLength first)
      (ReuseFree.lowerFixedByteHash algorithm length outputLength second) := by
  unfold lowerFixedByteHash ReuseFree.lowerFixedByteHash
  refine Twin.bindFact (fact := fun chunks state =>
      Rejected state ∨ chunks.length = bytesChunkCount length) (twin_byteChunks _ _ _)
    (fun _ _ _ _ => trivial) (fun state _ => byteChunks_count length first state)
    (fun _ _ _ held grows => held.imp_left (·.grows grows)) fun chunks paired => ?_
  same_length count chunks paired
  have wide := digest_width algorithm known
  refine (twin_alignedDigest (clean := chunks.length = bytesChunkCount length) known outputLength
    (digest_single algorithm known _ _) (wide _ _).1 (wide [] none).2 (fun packed out => ?_)
    (fun packed out => ?_)).weaken fun pairs state held => ⟨held.1.reverse, held.2.1⟩
  all_goals
    rw [digest_row layout out _ algorithm known, digestAlignment_bytes _ _ _ (by
      simpa [count] using packed)]
    rfl

theorem twin_pointDigest (operands others : List String) : Twin layout Anywhere
    (fun pairs state => Each (Linked pairs) operands others ∧
      (Rejected state ∨ operands.length = 5))
    (lowerAlignedDigest "keccak256" 32 pointAlignment operands ("keccak256", operands, some 96))
    (ReuseFree.lowerAlignedDigest "keccak256" 32 pointAlignment others
      ("keccak256", others, some 96)) := by
  same_length count operands others
  have wide := digest_width "keccak256" (by decide)
  refine twin_alignedDigest (clean := operands.length = 5) (by decide) 32
    (digest_single _ (by decide) _ _) (wide _ _).1 (wide [] none).2 (fun five out => ?_)
    (fun five out => ?_)
  · rw [digest_row layout out _ _ (by decide), digestAlignment_point _ five]
  · rw [digest_row layout out _ _ (by decide), digestAlignment_point _ (count.trans five)]

section Fab

variable {clean : Prop} (fingerprint : String) (alignment : Json) (operands others : List String)

theorem twin_sha512Fab (same : clean → layout ("fab:" ++ fingerprint) = alignment) :
    Twin layout Anywhere (Hashed clean operands others)
      (lowerAlignedDigest "sha512" 64 alignment operands
        ("sha512_fab:" ++ fingerprint, operands, none))
      (ReuseFree.lowerAlignedDigest "sha512" 64 alignment others
        ("sha512_fab:" ++ fingerprint, others, none)) := by
  have named := (tagged fingerprint "sha512_fab" (by decide)).1
  refine twin_alignedDigest (clean := clean) (by decide) 64
    (single_key (stem := "sha512_fab") named (by decide))
    (width_single (stem := "sha512_fab") named (by decide))
    (fun held => absurd (named.symm.trans held) (by decide)) (fun holds out => ?_)
    (fun holds out => ?_)
  all_goals rw [sha512Fab_row, same holds]

theorem twin_keccak256Fab (same : clean → layout ("fab:" ++ fingerprint) = alignment) :
    Twin layout Anywhere (Hashed clean operands others)
      (lowerAlignedDigest "keccak256" 32 alignment operands
        ("keccak256_fab:" ++ fingerprint, operands, none))
      (ReuseFree.lowerAlignedDigest "keccak256" 32 alignment others
        ("keccak256_fab:" ++ fingerprint, others, none)) := by
  have named := (tagged fingerprint "keccak256_fab" (by decide)).1
  refine twin_alignedDigest (clean := clean) (by decide) 32
    (single_key (stem := "keccak256_fab") named (by decide))
    (width_single (stem := "keccak256_fab") named (by decide))
    (fun held => absurd (named.symm.trans held) (by decide)) (fun holds out => ?_)
    (fun holds out => ?_)
  all_goals rw [keccak256Fab_row, same holds]

theorem twin_persistentHash (kind : String)
    (same : clean → persistentAlignment layout kind = alignment) :
    Twin layout Anywhere (Hashed clean operands others)
      (lowerPersistentHash kind alignment operands)
      (ReuseFree.lowerPersistentHash kind alignment others) := by
  rw [persistentHash_shape, ReuseFree.persistentHash_shape]
  have named : family ("persistent_hash:" ++ kind) = "persistent_hash" := by
    have spelled : "persistent_hash" ++ ":" = "persistent_hash:" := by decide
    exact spelled ▸ (tagged kind "persistent_hash" (by decide)).1
  refine Twin.bind (twin_digestRow (clean := clean) (by decide)
    (single_key (stem := "persistent_hash") named (by decide))
    (width_single (stem := "persistent_hash") named (by decide))
    (fun load => absurd (named.symm.trans load) (by decide)) (fun holds out => ?_)
    fun holds out => ?_) fun _ _ => by twin
  all_goals rw [persistentHash_row, same holds]

end Fab

section Hashes

variable (operands others : List String)

@[twin_rule] theorem twin_hash32 : Twin layout Anywhere (Many operands others)
    (lowerPersistentHash "bytes32" bytes32Alignment operands)
    (ReuseFree.lowerPersistentHash "bytes32" bytes32Alignment others) :=
  (twin_persistentHash (clean := True) _ _ _ _ fun _ => alignment_bytes32 layout).weaken
    fun _ _ held => ⟨held, .inr trivial⟩

@[twin_rule] theorem twin_hashNative : Twin layout Anywhere (Many operands others)
    (lowerPersistentHash "native-field" nativeFieldAlignment operands)
    (ReuseFree.lowerPersistentHash "native-field" nativeFieldAlignment others) :=
  (twin_persistentHash (clean := True) _ _ _ _ fun _ => alignment_nativeField layout).weaken
    fun _ _ held => ⟨held, .inr trivial⟩

@[twin_rule] theorem twin_hash32Vector (count : Nat) : Twin layout Anywhere (Many operands others)
    (lowerPersistentHash ("bytes32-vector:" ++ toString count) (bytes32VectorAlignment count)
      operands)
    (ReuseFree.lowerPersistentHash ("bytes32-vector:" ++ toString count)
      (bytes32VectorAlignment count) others) :=
  (twin_persistentHash (clean := True) _ _ _ _ fun _ =>
    alignment_bytes32Vector layout count).weaken fun _ _ held => ⟨held, .inr trivial⟩

@[twin_rule] theorem twin_hashNativeVector (count : Nat) :
    Twin layout Anywhere (Many operands others)
      (lowerPersistentHash ("native-field-vector:" ++ toString count)
        (nativeFieldVectorAlignment count) operands)
      (ReuseFree.lowerPersistentHash ("native-field-vector:" ++ toString count)
        (nativeFieldVectorAlignment count) others) :=
  (twin_persistentHash (clean := True) _ _ _ _ fun _ =>
    alignment_nativeVector layout count).weaken fun _ _ held => ⟨held, .inr trivial⟩

end Hashes

@[twin_rule] theorem twin_fromBytes32 (target : Ty) (values others : List String) :
    Twin layout Anywhere (Many values others) (lowerFromBytes32 target values)
      (ReuseFree.lowerFromBytes32 target others) := by
  rw [fromBytes32_shape, ReuseFree.fromBytes32_shape]
  twin

@[twin_rule] theorem twin_fromBytes (target : Ty) (length : Nat) :
    Twin layout Anywhere (Operand first second) (lowerFromBytes target length first)
      (ReuseFree.lowerFromBytes target length second) := by
  unfold lowerFromBytes ReuseFree.lowerFromBytes
  refine Twin.bind (by twin) fun chunks paired => ?_
  split
  · twin
  · split
    · exact Twin.shaped (fromBytesRow_shape _ length chunks)
        (ReuseFree.fromBytesRow_shape _ length paired) (by twin)
    · exact Twin.shaped (fromBytesRow_shape _ length chunks)
        (ReuseFree.fromBytesRow_shape _ length paired) (by twin)
    · twin

/-- Compare a decoded point with the chunks it came from. -/
theorem twin_roundtrip (chunks others : List String) (encoded again : ByteOperands) :
    Twin layout Anywhere (fun pairs _ => LinkedBytes pairs encoded again ∧
        Each (Linked pairs) chunks others)
      (forIn (chunks.zip encoded.values) ⟨⟩ fun (one, two) _ => do
        assertEqual one two
        pure (ForInStep.yield PUnit.unit))
      (forIn (others.zip again.values) ⟨⟩ fun (one, two) _ => do
        ReuseFree.assertEqual one two
        pure (ForInStep.yield PUnit.unit)) := by
  refine Twin.given (fact := others.length = chunks.length ∧
      again.values.length = encoded.values.length)
    (fun _ _ held => ⟨held.2.length.symm, held.1.2.length.symm⟩) fun ⟨one, two⟩ => ?_
  let zipped := (chunks.zip encoded.values).zip (others.zip again.values)
  have steps := Twin.forPairs (layout := layout) (context := fun pairs _ =>
      LinkedBytes pairs encoded again ∧ Each (Linked pairs) chunks others) zipped
    (step := fun item _ => do
      assertEqual item.1 item.2
      pure (ForInStep.yield PUnit.unit))
    (other := fun item _ => do
      ReuseFree.assertEqual item.1 item.2
      pure (ForInStep.yield PUnit.unit)) fun item member => by
    refine Twin.bind (twin_assertEqual.weaken fun pairs _ held => ?_) fun _ _ =>
      Twin.pure fun _ _ _ => trivial
    obtain ⟨index, below, rfl⟩ := List.mem_iff_getElem.mp member
    have inside := below
    simp only [zipped, List.length_zip] at inside
    simp only [zipped, List.getElem_zip]
    have left := linked_zip held.2 (chunks[index]'(by omega), others[index]'(by omega))
      (List.mem_iff_getElem.mpr ⟨index, by simp; omega, by simp⟩)
    have right := linked_zip held.1.2
      (encoded.values[index]'(by omega), again.values[index]'(by omega))
      (List.mem_iff_getElem.mpr ⟨index, by simp; omega, by simp⟩)
    exact ⟨left, right⟩
  have lengths : (chunks.zip encoded.values).length = (others.zip again.values).length := by
    simp [one, two]
  rwa [List.map_fst_zip (by omega), List.map_snd_zip (by omega)] at steps

/-- The steps after the length check of a decoded point. -/
local macro "decoded_point" : tactic => `(tactic| (
  refine Twin.bind ?_ fun chunks others => ?_
  · twin
  refine Twin.bind ?_ fun _ _ => ?_
  · twin
  refine Twin.bind ?_ fun _ _ => ?_
  · twin
  refine Twin.bind ?_ fun encoded again => ?_
  · twin
  exact Twin.bind ((twin_roundtrip chunks others encoded again).weaken (by links))
    fun _ _ => by twin))

@[twin_rule] theorem twin_foreignFromBytes (kind : Foreign.Kind) (length : Nat) :
    Twin layout Anywhere (Operand first second) (lowerForeignFromBytes kind length first)
      (ReuseFree.lowerForeignFromBytes kind length second) := by
  by_cases empty : length = 0
  · subst empty
    have zero : ((0 : Nat) == 0) = true := rfl
    cases kind <;>
      simp only [lowerForeignFromBytes, ReuseFree.lowerForeignFromBytes, zero, ite_true]
      <;> twin
  · rw [foreignFromBytes_shape _ _ _ empty, ReuseFree.foreignFromBytes_shape _ _ _ empty]
    cases kind with
    | base | scalar => twin
    | point curve =>
      dsimp only
      split
      · decoded_point
      · refine Twin.bind ?_ fun _ _ => ?_
        · twin
        decoded_point

@[twin_rule] theorem twin_nativeAdd (left right : _root_.Bool) :
    Twin layout Anywhere (Two a a' b b') (nativeAdd left right a b)
      (ReuseFree.nativeAdd left right a' b') := by
  unfold nativeAdd ReuseFree.nativeAdd
  twin

@[twin_rule] theorem twin_constrainUnsigned (maximum : Nat) : Twin layout Anywhere (One a a')
    (constrainUnsigned maximum a) (constrainUnsigned maximum a') := by
  unfold constrainUnsigned
  twin

@[twin_rule] theorem twin_constrainType (ty : Ty) : Twin layout Anywhere (One a a')
    (constrainType ty a) (constrainType ty a') := by
  unfold constrainType
  twin

@[twin_rule] theorem twin_nativeUIntAdd (maximum : Nat) (left right : _root_.Bool) :
    Twin layout Anywhere (Two a a' b b') (nativeUIntAdd maximum left right a b)
      (ReuseFree.nativeUIntAdd maximum left right a' b') := by
  unfold nativeUIntAdd ReuseFree.nativeUIntAdd
  twin

@[twin_rule] theorem twin_bindPublic (values others : List String) :
    Twin layout Anywhere (Many values others) (bindPublic values) (bindPublic others) := by
  unfold bindPublic
  twin

/-- Choose between two lists of chunks with one bit. -/
theorem twin_selectChunks (bit bit' : String) (yes no yes' no' : List String) :
    Twin layout Anywhere (fun pairs state => Linked pairs bit bit' ∧
        (Rejected state ∨ BitText state.instructions.toList bit) ∧
        Each (Linked pairs) yes yes' ∧ Each (Linked pairs) no no')
      ((yes.zip no).mapM fun (yes, no) => selectOperands bit yes no)
      ((yes'.zip no').mapM fun (yes, no) => ReuseFree.selectOperands bit' yes no) := by
  refine Twin.given (fact := yes'.length = yes.length ∧ no'.length = no.length)
    (fun _ _ held => ⟨held.2.2.1.length.symm, held.2.2.2.length.symm⟩) fun ⟨one, two⟩ => ?_
  let zipped := (yes.zip no).zip (yes'.zip no')
  have steps := Twin.mapPairs (layout := layout) (context := fun pairs state =>
      Linked pairs bit bit' ∧ (Rejected state ∨ BitText state.instructions.toList bit) ∧
        Each (Linked pairs) yes yes' ∧ Each (Linked pairs) no no') zipped
    (step := fun item => selectOperands bit item.1 item.2)
    (other := fun item => ReuseFree.selectOperands bit' item.1 item.2) fun item member => by
    refine twin_select.weaken fun pairs _ held => ?_
    obtain ⟨index, below, rfl⟩ := List.mem_iff_getElem.mp member
    have inside := below
    simp only [zipped, List.length_zip] at inside
    simp only [zipped, List.getElem_zip]
    have left := linked_zip held.2.2.1 (yes[index]'(by omega), yes'[index]'(by omega))
      (List.mem_iff_getElem.mpr ⟨index, by simp; omega, by simp⟩)
    have right := linked_zip held.2.2.2 (no[index]'(by omega), no'[index]'(by omega))
      (List.mem_iff_getElem.mpr ⟨index, by simp; omega, by simp⟩)
    exact ⟨held.1, left, right, held.2.1⟩
  have lengths : (yes.zip no).length = (yes'.zip no').length := by simp [one, two]
  rwa [List.map_fst_zip (by omega), List.map_snd_zip (by omega)] at steps

end Noctium.Verification.ReuseTwin
