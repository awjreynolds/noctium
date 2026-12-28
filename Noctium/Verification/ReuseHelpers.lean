import Noctium.Verification.ReuseTactic

/-! Each production helper keeps the cache trace. Most are one `cachedRow`
whose key gives its row back, so the proof is that equation plus its names. -/
namespace Noctium.Verification.ReuseHelpers

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseCode ReuseKeys
  ReuseTrace
  ReuseTactic

open Noctium.Zkir (Atom Digest Gate Lane WrittenRow)
open Noctium.Backend.Zkir.Internal (rejectLowering encodeFreshOutputs encodeCachedOutputs
  lowerJubjubScalarFromNative lowerJubjubScalarToNative lowerPointCoordinates
  lowerPointFromCoordinatesFresh lowerPointFromCoordinatesFinish lowerPointFromCoordinates
  lowerForeignConstant encodeForeign assertEqual assertForeignNonzero lowerForeignUnary
  lowerForeignBinary lowerTypedBoolConstant selectOperands lowerNativeToBool lowerBoolGate
  scalePackedBytes packBytesRecAux packBytesRec packBytes encodeBytes32Fresh
  lowerPersistentHashFresh encodeBytes32 lowerPersistentHash encodeByte lowerToBytes32Bytes
  lowerToBytes32 bytes32Chunks lowerBytesFromChunks byteChunks lowerFixedBytesFromChunks
  encodeFixedBytes lowerAlignedDigestFresh lowerAlignedDigest lowerFixedByteHash
  lowerForeignToBytes lowerForeignFromBytes lowerFixedReverse lowerFixedSlice lowerFixedConcat
  lowerByteAtFromBytes lowerFixedByteAt lowerRawFixedByteAt lowerReversedBytes32ByteAt
  nativeTypeName lowerFromBytes32 lowerFromBytes alignedBytes32Fields alignedBytes32Value)

variable {layout : String → Json} {inputs : List String} {clean : Prop}

attribute [keep_rule] keeps_reject

theorem single_key {key : Zkir.ExpressionKey} {stem : String} (named : family key.1 = stem)
    (ordinary : stem ∉ ["native_to_bool", "typed_bool", "from_coordinates_jubjub",
      "encode_foreign", "encode_bytes32", "encode_bytes"]) :
    compound key = false ∧ position key = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ordinary
  simp [compound, position, named, ordinary]

theorem group_key {key : Zkir.ExpressionKey} {stem : String} {index : Nat}
    (named : family key.1 = stem) (grouped : stem ∈ ["encode_foreign", "encode_bytes32",
      "encode_bytes"]) (slot : key.2.2 = some index) :
    compound key = false ∧ position key = index := by
  have simple : stem ≠ "native_to_bool" ∧ stem ≠ "typed_bool" ∧
      stem ≠ "from_coordinates_jubjub" := by
    revert grouped
    clear named
    revert stem
    decide
  simp [compound, position, named, simple, grouped, slot]

macro "plain_key " stem:str : tactic => `(tactic|
  exact single_key (stem := $stem) (by show family $stem = $stem; decide) (by decide))

macro "tagged_key " stem:str rest:term : tactic => `(tactic| (
  have parts := tagged $rest $stem (by decide)
  have spelled : ($stem ++ ":" : String) = $(Lean.Syntax.mkStrLit (stem.getString ++ ":")) :=
      by decide
  rw [spelled] at parts
  exact single_key (stem := $stem) parts.1 (by decide)))

/-- One emitted row whose key reads back to it. -/
theorem keeps_single {key : Zkir.ExpressionKey} {row : String → Json}
    {operation : StateM LowerState String} (shape : operation = cachedRow key row)
    (single : compound key = false ∧ position key = 0)
    (reads : clean → ∀ out, keyRow layout key [out] = row out)
    (names : ∀ out, ∀ name ∈ mentions (row out),
      name = out ∨ name ∈ inputs ∨ ∀ next, Below next name)
    (built : ∀ out, Built (row out) := by exact fun _ => ⟨_, _, rfl⟩) :
    Keeps clean layout inputs operation :=
  shape ▸ keeps_keyRow single.1 single.2 reads names built

@[keep_rule] theorem keeps_binary (op : Binary) (a b : String) :
    Keeps clean layout [a, b] (binary op a b) := by
  have row : ∀ stem ∈ ["add", "mul", "test_eq"], binary op a b = cachedRow (stem, [a, b], none)
      (fun out => instruction stem [("a", toJson a), ("b", toJson b), ("output", toJson out)]) →
      Keeps clean layout [a, b] (binary op a b) := fun stem known shape =>
    keeps_single shape (by clear shape; revert known stem; simp only [compound, position]; decide)
      (fun _ out => binary_row layout a b out stem known) (by row_names)
  cases op
  · exact row "add" (by decide) rfl
  · exact row "mul" (by decide) rfl
  · exact row "test_eq" (by decide) rfl

theorem keeps_copy (a : String) : Keeps clean layout [a] (unary .copy a) :=
  keeps_single (key := ("copy", [a], none)) (row := fun out => instruction "copy"
    [("val", toJson a), ("output", toJson out)]) rfl (by plain_key "copy")
    (fun _ out => copy_row layout a out) (by row_names)

@[keep_rule] theorem keeps_unary (op : Unary) (a : String) :
    Keeps clean layout [a] (unary op a) := by
  have row : ∀ stem ∈ ["neg", "inv", "not"], unary op a = cachedRow (stem, [a], none)
      (fun out => instruction stem [("a", toJson a), ("output", toJson out)]) →
      Keeps clean layout [a] (unary op a) := fun stem known shape =>
    keeps_single shape (by clear shape; revert known stem; simp only [compound, position]; decide)
      (fun _ out => unary_row layout a out stem known) (by row_names)
  cases op
  · exact row "neg" (by decide) rfl
  · exact row "inv" (by decide) rfl
  · exact row "not" (by decide) rfl
  · exact keeps_copy a

@[keep_rule] theorem keeps_nativeAdd (leftZero rightZero : _root_.Bool) (a b : String) :
    Keeps clean layout [a, b] (nativeAdd leftZero rightZero a b) := by
  unfold nativeAdd
  keep

/-- A fresh name used by later rows but never cached. -/
@[keep_rule] theorem keeps_fresh : Keeps clean layout inputs fresh := by
  unfold Keeps
  refine ⟨?_, .blind fun _ => rfl⟩
  intro state traced _ _
  have le : state.next ≤ state.next + 1 := Nat.le_succ _
  have grows : Grows state {state with next := state.next + 1} :=
    ⟨le, ⟨[], by simp⟩, fun _ member => member⟩
  refine ⟨⟨?_, ?_, ?_, traced.coordinates, ?_, ?_, ?_, traced.built⟩, grows, ?_⟩
  · exact fun raw member name shown => (traced.rows raw member name shown).mono le
  · exact traced.cache.imp (·.grows grows) fun cached key out member =>
      (cached key out member).grows grows
  · exact fun key out member => (traced.results key out member).mono le
  · exact fun point x y member => ⟨(traced.coordinateNames point x y member).1.mono le,
      (traced.coordinateNames point x y member).2.mono le⟩
  · exact fun name text member => (traced.aliases name text member).mono le
  · exact fun name bytes member text shown =>
        (traced.byteAliases name bytes member text shown).mono le
  · intro text member
    rw [List.mem_singleton.mp member]
    exact Below.fresh (Nat.lt_succ_self _)

@[keep_rule] theorem keeps_constrainUnsigned (maximum : Nat) (value : String) :
    Keeps clean layout [value] (constrainUnsigned maximum value) := by
  unfold constrainUnsigned
  keep

theorem keeps_nativeUIntAdd (maximum : Nat) (leftZero rightZero : _root_.Bool) (a b : String) :
    Keeps clean layout [a, b] (nativeUIntAdd maximum leftZero rightZero a b) := by
  unfold nativeUIntAdd
  keep

@[keep_rule] theorem keeps_constrainType (ty : Ty) (value : String) :
    Keeps clean layout [value] (constrainType ty value) := by
  unfold constrainType
  keep

theorem jubjubFromNative_shape (value : String) : lowerJubjubScalarFromNative value =
    cachedRow ("jubjub_scalar_from_native", [value], none) (fun out =>
      instruction "jubjub_scalar_from_native" [("native", toJson value), ("output", toJson out)]) :=
  rfl

@[keep_rule] theorem keeps_jubjubFromNative (value : String) :
    Keeps clean layout [value] (lowerJubjubScalarFromNative value) :=
  keeps_single (jubjubFromNative_shape value) (by plain_key "jubjub_scalar_from_native")
    (fun _ out => jubjubFromNative_row layout value out) (by row_names)

theorem jubjubToNative_shape (value : String) : lowerJubjubScalarToNative value =
    cachedRow ("encode_jubjub_scalar", [value], none) (fun out =>
      instruction "encode" [("input", toJson value), ("outputs", toJson [out])]) := rfl

@[keep_rule] theorem keeps_jubjubToNative (value : String) :
    Keeps clean layout [value] (lowerJubjubScalarToNative value) :=
  keeps_single (jubjubToNative_shape value) (by plain_key "encode_jubjub_scalar")
    (fun _ out => jubjubToNative_row layout value out) (by row_names)

theorem encodeByte_shape (value : String) : encodeByte value =
    cachedRow ("encode_byte", [value], none) (fun out =>
      instruction "encode" [("input", toJson value), ("outputs", toJson [out])]) := rfl

@[keep_rule] theorem keeps_encodeByte (value : String) :
    Keeps clean layout [value] (encodeByte value) :=
  keeps_single (encodeByte_shape value) (by plain_key "encode_byte")
    (fun _ out => encodeByte_row layout value out) (by row_names)

theorem toBytes_shape (value : String) : lowerToBytes32Bytes value =
    cachedRow ("to_bytes", [value], none) (fun out =>
      instruction "to_bytes" [("input", toJson value), ("output", toJson out)]) := by
  unfold lowerToBytes32Bytes
  cached_shape ("to_bytes", [value], none)

@[keep_rule] theorem keeps_toBytes (value : String) :
    Keeps clean layout [value] (lowerToBytes32Bytes value) :=
  keeps_single (toBytes_shape value) (by plain_key "to_bytes")
    (fun _ out => toBytes_row layout value out) (by row_names)

theorem bytesFromChunks_shape (low high : String) : lowerBytesFromChunks low high =
    cachedRow ("bytes_from_natives", [low, high], some 32) (fun out =>
      instruction "bytes_from_natives" [("inputs", toJson [low, high]), ("len", toJson (32 : Nat)),
        ("output", toJson out)]) := rfl

@[keep_rule] theorem keeps_bytesFromChunks (low high : String) :
    Keeps clean layout [low, high] (lowerBytesFromChunks low high) :=
  keeps_single (bytesFromChunks_shape low high) (by plain_key "bytes_from_natives")
    (fun _ out => bytesFromNatives_row layout out [low, high] 32) (by row_names)

theorem fixedBytes_shape (length : Nat) (chunks : List String) (positive : length ≠ 0) :
    lowerFixedBytesFromChunks length chunks =
      cachedRow ("bytes_from_natives", chunks, some length) (fun out =>
        instruction "bytes_from_natives" [("inputs", toJson chunks), ("len", toJson length),
          ("output", toJson out)]) := by
  have nonzero : (length == 0) = false := by simpa using positive
  simp only [lowerFixedBytesFromChunks, nonzero]
  rfl

@[keep_rule] theorem keeps_fixedBytes (length : Nat) (chunks : List String) :
    Keeps clean layout chunks (lowerFixedBytesFromChunks length chunks) := by
  by_cases empty : length = 0
  · subst empty
    unfold lowerFixedBytesFromChunks
    refine keeps_rejected ?_
    keep
  · exact keeps_single (fixedBytes_shape length chunks empty) (by plain_key "bytes_from_natives")
      (fun _ out => bytesFromNatives_row layout out chunks length) (by row_names)

theorem select_shape (bit yes no : String) (different : yes ≠ no) : selectOperands bit yes no =
    cachedRow ("cond_select", [bit, yes, no], none) (fun out => instruction "cond_select"
      [("bit", toJson bit), ("a", toJson yes), ("b", toJson no), ("output", toJson out)]) := by
  have unequal : (yes == no) = false := by simpa using different
  simp only [selectOperands, unequal]
  rfl

@[keep_rule] theorem keeps_select (bit yes no : String) :
    Keeps clean layout [bit, yes, no] (selectOperands bit yes no) := by
  by_cases same : yes = no
  · subst same
    simp only [selectOperands, beq_self_eq_true, ite_true]
    keep
  · exact keeps_single (select_shape bit yes no same) (by plain_key "cond_select")
      (fun _ out => select_row layout bit yes no out) (by row_names)

theorem boolConstant_shape (value : _root_.Bool) : lowerTypedBoolConstant value =
    cachedRow ("load_constant:Bool", [if value then "0x01" else "0x00"], none) (fun out =>
      instruction "load_constant" [("type", toJson ("Bool" : String)),
        ("encoding", toJson [if value then "0x01" else "0x00"]), ("output", toJson out)]) := rfl

theorem boolConstant_single (operands : List String) :
    compound ("load_constant:Bool", operands, none) = false ∧
      position ("load_constant:Bool", operands, none) = 0 :=
  single_key (stem := "load_constant") (by show family "load_constant:Bool" = _; decide) (by decide)

@[keep_rule] theorem keeps_boolConstant (value : _root_.Bool) :
    Keeps clean layout inputs (lowerTypedBoolConstant value) :=
  keeps_single (boolConstant_shape value) (boolConstant_single _)
    (fun _ out => constant_row layout out _ "Bool") (by row_names)

theorem keeps_fixedRow {stem rest : String} {name : String} (spelled : name = stem ++ ":" ++ rest)
    (known : stem ∈ ["encode_foreign", "from_coordinates", "load_constant", "ec_mul_generator",
      "ec_mul", "encode_bytes", "persistent_hash", "sha512_fab", "keccak256_fab",
      "foreign_to_bytes", "slice", "from_bytes", "foreign_from_bytes", "bytes32-vector",
      "native-field-vector", "fab", "fab-commit", "typed_bool"])
    (ordinary : stem ∉ ["native_to_bool", "typed_bool", "from_coordinates_jubjub",
      "encode_foreign", "encode_bytes32", "encode_bytes"])
    {operands : List String} {number : Option Nat} {row : String → Json}
    (reads : clean → ∀ out, keyRow layout (name, operands, number) [out] = row out)
    (names : ∀ out, ∀ text ∈ mentions (row out),
      text = out ∨ text ∈ inputs ∨ ∀ next, Below next text)
    (built : ∀ out, Built (row out) := by exact fun _ => ⟨_, _, rfl⟩) :
    Keeps clean layout inputs (cachedRow (name, operands, number) row) := by
  have single := single_key (key := (name, operands, number)) (stem := stem)
    (by rw [spelled]; exact (tagged rest stem known).1) ordinary
  exact keeps_keyRow single.1 single.2 reads names built

theorem foreignConstant_shape (kind : Foreign.Kind) (values : List Nat) :
    lowerForeignConstant kind (.ok values) =
      cachedRow ("load_constant:" ++ kind.nativeName, values.map fieldImmediate, none) (fun out =>
        instruction "load_constant" [("type", toJson kind.nativeName),
          ("encoding", toJson (values.map fieldImmediate)), ("output", toJson out)]) := rfl

@[keep_rule] theorem keeps_foreignConstant (kind : Foreign.Kind)
    (encoding : Except String (List Nat)) :
    Keeps clean layout inputs (lowerForeignConstant kind encoding) := by
  have constant : ∀ {fact names} values, Keeps fact layout names
      (lowerForeignConstant kind (.ok values)) := by
    intro fact names values
    rw [foreignConstant_shape]
    exact keeps_fixedRow (stem := "load_constant") (rest := kind.nativeName) (by rfl) (by decide)
      (by decide) (fun _ out => constant_row layout out _ _) (by row_names)
  cases encoding with
  | ok values => exact constant values
  | error message =>
    exact keeps_rejected (next := fun _ => lowerForeignConstant kind (.ok [])) (constant [])

theorem foreignGenerator_shape (curve : Foreign.Curve) (value : String) :
    lowerForeignUnary (.mulGenerator curve) value =
      cachedRow ("ec_mul_generator:" ++ curve.name, [value], none) (fun out =>
        instruction "ec_mul_generator" [("scalar", toJson value), ("output", toJson out)]) := by
  rfl

theorem foreignMul_shape (curve : Foreign.Curve) (left right : String) :
    lowerForeignBinary (.ecMul curve) left right =
      cachedRow ("ec_mul:" ++ curve.name, [left, right], none) (fun out =>
        instruction "ec_mul" [("a", toJson left), ("scalar", toJson right),
          ("output", toJson out)]) := by
  rfl

private theorem coordinates_shape (point : String) : lowerPointCoordinates point = (do
    match (← get).pointCoordinates.lookup point with
    | some outputs => pure outputs
    | none => do
      let x ← fresh
      let y ← fresh
      emit (.intoCoordinates point (x, y))
      modify fun state => {state with pointCoordinates := (point, (x, y)) :: state.pointCoordinates}
      pure (x, y)) := by
  funext state
  cases hit : state.pointCoordinates.lookup point <;>
    simp only [lowerPointCoordinates, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, hit]

@[keep_rule] theorem keeps_coordinates (point : String) :
    Keeps clean layout [point] (lowerPointCoordinates point) := by
  suffices moves : Advances clean layout [point] (lowerPointCoordinates point) by
    unfold Keeps
    refine ⟨moves, ?_⟩
    have grows := fun state traced sound below => (moves state traced sound below).2.1
    rw [coordinates_shape] at grows ⊢
    refine Covers.point (next := fun found => match found with
      | some outputs => pure outputs
      | none => _) (fun found => ?_) grows
    cases found with
    | some _ => exact .blind (blind_pure _)
    | none => exact .blind fun _ => rfl
  intro state traced _ below
  cases hit : state.pointCoordinates.lookup point with
  | some outputs =>
    have run : (lowerPointCoordinates point).run state = (outputs, state) := by
      simp [lowerPointCoordinates, hit]
      rfl
    rw [run]
    have names := traced.coordinateNames point outputs.1 outputs.2
      (ScalarValidationMeaning.lookup_member hit)
    refine ⟨traced, Grows.refl _, fun text member => ?_⟩
    simp only [Texts.texts, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact names.1.below
    · exact names.2.below
  | none =>
    let raw := instruction "into_coordinates" [("point", toJson point),
      ("outputs", toJson [freshName state.next, freshName (state.next + 1)])]
    have run : (lowerPointCoordinates point).run state =
        ((freshName state.next, freshName (state.next + 1)), {state with
          next := state.next + 2
          instructions := state.instructions.push raw
          pointCoordinates := (point, (freshName state.next, freshName (state.next + 1))) ::
            state.pointCoordinates}) := by
      simp [lowerPointCoordinates, hit, fresh, emit, StateT.run_get, raw, freshName]
      rfl
    rw [run]
    have le : state.next ≤ state.next + 2 := by omega
    have first : Below (state.next + 2) (freshName state.next) := Below.fresh (by omega)
    have second : Below (state.next + 2) (freshName (state.next + 1)) := Below.fresh (by omega)
    have known : ∀ name ∈ mentions raw, Below (state.next + 2) name := by
      intro name member
      have shown := mentions_instruction member
      simp only [fieldTexts, List.flatMap_cons, List.flatMap_nil, texts_string, texts_list] at shown
      simp at shown
      rcases shown with rfl | rfl | rfl
      · exact (below _ (by simp)).mono le
      · exact first
      · exact second
    have base := traced.extend raw ⟨_, _, rfl⟩ le known [] (by simp)
    have grows : Grows {state with
        next := state.next + 2
        instructions := state.instructions.push raw} {state with
        next := state.next + 2
        instructions := state.instructions.push raw
        pointCoordinates := (point, (freshName state.next, freshName (state.next + 1))) ::
          state.pointCoordinates} := ⟨Nat.le_refl _, ⟨[], by simp⟩, fun _ member => member⟩
    refine ⟨{
      rows := base.rows
      cache := base.cache.imp (·.grows grows) fun cached key out member =>
        (cached key out member).grows grows
      results := base.results
      coordinates := ?_
      coordinateNames := ?_
      aliases := base.aliases
      byteAliases := base.byteAliases
      built := base.built}, grows_push _ le fun _ member => member, ?_⟩
    · intro found x y member
      rcases List.mem_cons.mp member with same | old
      · cases same
        simp [raw]
      · exact base.coordinates found x y old
    · intro found x y member
      rcases List.mem_cons.mp member with same | old
      · cases same
        exact ⟨⟨_, by show _ < state.next + 2; omega, rfl⟩, ⟨_, Nat.lt_succ_self _, rfl⟩⟩
      · exact base.coordinateNames found x y old
    · intro text member
      simp only [Texts.texts, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact first
      · exact second

theorem fresh_run (row : List String → WrittenRow)
    (keys : List Zkir.ExpressionKey) (state : LowerState) :
    let outs := (List.range keys.length).map fun index => freshName (state.next + index)
    (encodeFreshOutputs row keys).run state = (outs, {state with
      next := state.next + keys.length
      instructions := state.instructions.push (row outs).write
      expressions := keys.zip outs ++ state.expressions}) := by
  simp only [encodeFreshOutputs, StateT.run_bind, fresh_names]
  rfl

/-- A multi-output row records one key per output. All keys read back to it. -/
theorem keeps_group (row : List String → WrittenRow) (opcode inputField : String) (value : Json)
    (keys : List Zkir.ExpressionKey)
    (shape : ∀ outs, (row outs).write =
      instruction opcode [(inputField, value), ("outputs", toJson outs)])
    (each : ∀ index (inside : index < keys.length), compound keys[index] = false ∧
      position keys[index] = index ∧ ∀ outs, keyRow layout keys[index] outs =
        instruction opcode [(inputField, value), ("outputs", toJson outs)])
    (names : ∀ text ∈ fieldTexts [(inputField, value)], text ∈ inputs) :
    Keeps clean layout inputs (encodeCachedOutputs row keys) := by
  suffices moves : Advances clean layout inputs
      (encodeCachedOutputs row keys) by
    unfold Keeps
    refine ⟨moves, Covers.rows (keys := keys) (next := fun cached =>
      if cached.all Option.isSome then pure (cached.filterMap id)
      else encodeFreshOutputs row keys) (fun found => .blind ?_) ?_⟩
    · split
      · exact blind_pure _
      · intro state
        rw [fresh_run, fresh_run]
        simp [forget]
    · intro found state _ _ _
      split
      · exact Grows.refl _
      · rw [fresh_run]
        exact grows_push _ (by omega) fun _ member => List.mem_append_right _ member
  intro state traced _ below
  by_cases hit : (keys.map fun key => state.expressions.lookup key).all Option.isSome
  · have run : (encodeCachedOutputs row keys).run state =
        ((keys.map fun key => state.expressions.lookup key).filterMap id, state) := by
      simp only [encodeCachedOutputs, StateT.run_bind, StateT.run_get, pure_bind, hit, ite_true]
      rfl
    rw [run]
    refine ⟨traced, Grows.refl _, fun text member => ?_⟩
    obtain ⟨found, held, same⟩ := List.mem_filterMap.mp member
    obtain ⟨key, _, lookup⟩ := List.mem_map.mp held
    simp only [id] at same
    exact (traced.results key text
      (ScalarValidationMeaning.lookup_member (lookup.trans same))).below
  · let outs := (List.range keys.length).map fun index => freshName (state.next + index)
    let raw := instruction opcode [(inputField, value), ("outputs", toJson outs)]
    have run : (encodeCachedOutputs row keys).run state = (outs, {state with
        next := state.next + keys.length
        instructions := state.instructions.push raw
        expressions := keys.zip outs ++ state.expressions}) := by
      simp only [encodeCachedOutputs, StateT.run_bind, StateT.run_get, pure_bind, hit]
      rw [show raw = (row outs).write from (shape outs).symm]
      exact fresh_run row keys state
    rw [run]
    have le : state.next ≤ state.next + keys.length := by omega
    have allocated : ∀ text ∈ outs, Allocated (state.next + keys.length) text := by
      intro text member
      obtain ⟨index, inside, rfl⟩ := List.mem_map.mp member
      exact Allocated.fresh (by have := List.mem_range.mp inside; omega)
    have known : ∀ name ∈ mentions raw, Below (state.next + keys.length) name := by
      intro name member
      have shown := mentions_instruction member
      have split : fieldTexts [(inputField, value), ("outputs", toJson outs)] =
          fieldTexts [(inputField, value)] ++ outs := by
        simp [fieldTexts, texts_list]
      rw [split] at shown
      rcases List.mem_append.mp shown with given | new
      · exact (below name (names name given)).mono le
      · exact (allocated name new).below
    refine ⟨traced.extend raw ⟨_, _, rfl⟩ le known _ fun key out member => ?_,
      grows_push _ le fun _ member => List.mem_append_right _ member,
      fun text member => (allocated text member).below⟩
    obtain ⟨index, inside, same⟩ := List.mem_iff_getElem.mp member
    have bounds : index < keys.length ∧ index < outs.length := by
      simpa [List.length_zip, Nat.lt_min] using inside
    rw [List.getElem_zip] at same
    cases same
    refine ⟨allocated _ (List.getElem_mem bounds.2), fun after _ here => ?_⟩
    have facts := each index bounds.1
    refine .row facts.1 (outs := outs) (by rw [facts.2.2]; exact instruction_real _ _)
      (fun text member => (allocated text member).named) ?_
      (by rw [facts.2.2]; exact here)
    rw [facts.2.1, List.getElem?_eq_getElem bounds.2]

theorem encodeBytes32_shape (bytes : String) : encodeBytes32 bytes = (do
    let outs ← encodeCachedOutputs (.bytesIntoNatives bytes)
      [("encode_bytes32", [bytes], some 0), ("encode_bytes32", [bytes], some 1)]
    pure (outs.headD "", (outs.drop 1).headD "")) := by
  funext state
  cases low : state.expressions.lookup ("encode_bytes32", [bytes], some 0) <;>
    cases high : state.expressions.lookup ("encode_bytes32", [bytes], some 1) <;>
    simp [encodeBytes32, encodeCachedOutputs, low, high, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure] <;> rfl

theorem headD_mem (names : List String) :
    (names.headD "" ∈ names ∨ names.headD "" = "") ∧
      ((names.drop 1).headD "" ∈ names ∨ (names.drop 1).headD "" = "") := by
  match names with
  | [] => simp
  | [_] => simp
  | _ :: _ :: _ => simp

@[keep_rule] theorem keeps_encodeBytes32 (bytes : String) :
    Keeps clean layout [bytes] (encodeBytes32 bytes) := by
  rw [encodeBytes32_shape]
  refine Keeps.bind (keeps_group _ "bytes_into_natives" "bytes" (toJson bytes) _ (fun _ => rfl)
      ?_ (by simp [fieldTexts, texts_string])) fun outs => ?_
  · intro index inside
    have named : family "encode_bytes32" = "encode_bytes32" := by decide
    have cases : index = 0 ∨ index = 1 := by simp at inside; omega
    rcases cases with rfl | rfl
    · have group := group_key (key := ("encode_bytes32", [bytes], some 0)) named (by decide) rfl
      exact ⟨group.1, group.2, fun outs => encodeBytes32_row layout bytes outs 0⟩
    · have group := group_key (key := ("encode_bytes32", [bytes], some 1)) named (by decide) rfl
      exact ⟨group.1, group.2, fun outs => encodeBytes32_row layout bytes outs 1⟩
  · refine Keeps.pure fun text member => ?_
    have heads := headD_mem outs
    simp only [Texts.texts, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    grind [below_empty]

theorem tagged_group {stem rest name : String} {operands : List String} {index : Nat}
    (spelled : name = stem ++ ":" ++ rest)
    (known : stem ∈ ["encode_foreign", "encode_bytes"]) :
    compound (name, operands, some index) = false ∧
      position (name, operands, some index) = index := by
  refine group_key (stem := stem) ?_ (by revert known stem; intros; simp_all; grind) rfl
  rw [spelled]
  exact (tagged rest stem (by revert known stem; intros; simp_all; grind)).1

@[keep_rule] theorem keeps_encodeForeign (kind : Foreign.Kind) (value : String) :
    Keeps clean layout [value] (encodeForeign kind value) := by
  refine keeps_group _ "encode" "input" (toJson value) _ (fun _ => rfl) ?_ (by simp [fieldTexts, texts_string])
  intro index inside
  simp only [List.getElem_map, List.getElem_range]
  have group := tagged_group (operands := [value]) (index := index) (rest := kind.nativeName)
    (name := "encode_foreign:" ++ kind.nativeName) (stem := "encode_foreign") (by rfl) (by decide)
  exact ⟨group.1, group.2, fun outs => encodeForeign_row layout value outs _ index⟩

@[keep_rule] theorem keeps_encodeFixedBytes (length : Nat) (bytes : String) :
    Keeps clean layout [bytes] (encodeFixedBytes length bytes) := by
  unfold encodeFixedBytes
  split
  · keep
  · refine Keeps.bind (keeps_group _ "bytes_into_natives" "bytes" (toJson bytes) _ (fun _ => rfl)
      ?_ ?_) fun outs => Keeps.pure (by held_names)
    · intro index inside
      simp only [List.getElem_map, List.getElem_range]
      have group := tagged_group (operands := [bytes]) (index := index) (rest := toString length)
        (name := "encode_bytes:" ++ toString length) (stem := "encode_bytes") (by rfl) (by decide)
      exact ⟨group.1, group.2, fun outs => encodeBytes_row layout bytes outs length index⟩
    · intro text member
      change text ∈ [bytes] ++ [] at member
      simpa using member

private theorem constant_present (value : _root_.Bool) (state : LowerState)
    (traced : Traced layout ((lowerTypedBoolConstant value).run state).2) :
    Named ((lowerTypedBoolConstant value).run state).1 ∧
      (Rejected ((lowerTypedBoolConstant value).run state).2 ∨
        keyRow layout ("load_constant:Bool", [if value then "0x01" else "0x00"], none)
          [((lowerTypedBoolConstant value).run state).1] ∈
            ((lowerTypedBoolConstant value).run state).2.instructions.toList) := by
  have entry : (("load_constant:Bool", [if value then "0x01" else "0x00"], none),
      ((lowerTypedBoolConstant value).run state).1) ∈
        ((lowerTypedBoolConstant value).run state).2.expressions := by
    rw [boolConstant_shape]
    cases hit : state.expressions.lookup
        ("load_constant:Bool", [if value then "0x01" else "0x00"], none) with
    | some output =>
      rw [cachedRow_hit hit]
      exact ScalarValidationMeaning.lookup_member hit
    | none =>
      rw [cachedRow_miss hit]
      exact List.mem_cons_self
  refine ⟨(traced.results _ _ entry).named,
    traced.cache.imp id fun cached => ?_⟩
  generalize ((lowerTypedBoolConstant value).run state).1 = found at entry ⊢
  have justified := cached _ _ entry
  generalize shape : (("load_constant:Bool", [if value then "0x01" else "0x00"], none) :
    Zkir.ExpressionKey) = key at justified
  cases justified with
  | row simple _ _ slot emitted =>
    subst shape
    rw [(boolConstant_single _).2] at slot
    rename_i outs _ _
    match outs, slot with
    | first :: rest, slot =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at slot
      subst slot
      have parts := tagged "Bool" "load_constant" (by decide)
      have spelled : "load_constant" ++ ":" ++ "Bool" = "load_constant:Bool" := by decide
      rw [spelled] at parts
      simpa only [keyRow, keyBody, parts.1, parts.2, Body.row, List.headD_cons, ite_false,
        Bool.false_eq_true] using emitted
  | nativeToBool =>
    exact absurd (congrArg Prod.fst shape) (by
      show ¬("load_constant:Bool" = "native_to_bool")
      decide)
  | boolGate =>
    have names := congrArg (fun key : Zkir.ExpressionKey => family key.1) shape
    rename_i opcode _ _ _ _ _ _ _
    have parts := tagged opcode "typed_bool" (by decide)
    have spelled : "typed_bool" ++ ":" = "typed_bool:" := by decide
    rw [spelled] at parts
    simp only [parts.1] at names
    exact absurd names (by decide)
  | jubjubPoint =>
    exact absurd (congrArg Prod.fst shape) (by
      show ¬("load_constant:Bool" = "from_coordinates_jubjub")
      decide)

@[keep_rule] theorem keeps_nativeToBool (value : String) :
    Keeps clean layout [value] (lowerNativeToBool value) := by
  suffices moves : Advances clean layout [value] (lowerNativeToBool value) by
    unfold Keeps
    refine ⟨moves, .cached (key := ("native_to_bool", [value], none)) (found := id) (miss := do
      let yes ← lowerTypedBoolConstant true
      let no ← lowerTypedBoolConstant false
      let output ← fresh
      emit (.select value yes no output)
      modify fun state => {state with
        expressions := (("native_to_bool", [value], none), output) :: state.expressions}
      pure output) (by lookup_shape lowerNativeToBool ("native_to_bool", [value], none)) ?_ moves⟩
    have constant := fun names value =>
      (keeps_boolConstant (clean := clean) (layout := layout) (inputs := names) value)
    have last : ∀ (yes no : String) state, Grows state ((do
        let output ← fresh
        emit (.select value yes no output)
        modify fun state => {state with
          expressions := (("native_to_bool", [value], none), output) :: state.expressions}
        pure output : StateM LowerState String).run state).2 := fun yes no state =>
      grows_push _ (Nat.le_succ _) fun _ member => List.mem_cons_of_mem _ member
    refine .bind (constant _ true) (fun yes => .bind (constant _ false)
      (fun no => .blind fun _ => rfl) fun no state _ _ _ => last yes no state) ?_
    intro yes state traced sound below
    exact (((constant _ false).at state traced sound below).2.1).trans (last _ _ _)
  intro state traced sound below
  cases hit : state.expressions.lookup ("native_to_bool", [value], none) with
  | some output =>
    have run : (lowerNativeToBool value).run state = (output, state) := by
      simp [lowerNativeToBool, hit]
      rfl
    rw [run]
    refine ⟨traced, Grows.refl _, fun text member => ?_⟩
    rw [List.mem_singleton.mp member]
    exact (traced.results _ output (ScalarValidationMeaning.lookup_member hit)).below
  | none =>
    have yesKeeps := keeps_boolConstant (clean := clean) (layout := layout) (inputs := []) true
    have noKeeps := keeps_boolConstant (clean := clean) (layout := layout) (inputs := []) false
    obtain ⟨yesTraced, yesGrows, yesBelow⟩ := yesKeeps.at state traced sound (by simp)
    obtain ⟨yesNamed, yesHere⟩ := constant_present true state yesTraced
    let first := (lowerTypedBoolConstant true).run state
    obtain ⟨noTraced, noGrows, noBelow⟩ := noKeeps.at first.2 yesTraced
      (sound.imp (·.grows yesGrows) id) (by simp)
    obtain ⟨noNamed, noHere⟩ := constant_present false first.2 noTraced
    let second := (lowerTypedBoolConstant false).run first.2
    let raw := instruction "cond_select" [("bit", toJson value), ("a", toJson first.1),
      ("b", toJson second.1), ("output", toJson (freshName second.2.next))]
    have run : (lowerNativeToBool value).run state = (freshName second.2.next, {second.2 with
        next := second.2.next + 1
        instructions := second.2.instructions.push raw
        expressions := (("native_to_bool", [value], none), freshName second.2.next) ::
          second.2.expressions}) := by
      simp only [lowerNativeToBool, StateT.run_bind, StateT.run_get, pure_bind, hit]
      rfl
    rw [run]
    refine ⟨noTraced.record ⟨_, _, rfl⟩ ?_ ?_, (yesGrows.trans noGrows).trans
      (grows_push raw (Nat.le_succ _) fun _ member => List.mem_cons_of_mem _ member), ?_⟩
    · intro name member
      have shown := mentions_instruction member
      simp only [fieldTexts, List.flatMap_cons, List.flatMap_nil, texts_string] at shown
      simp at shown
      rcases shown with rfl | rfl | rfl | rfl
      · exact (below _ (by simp)).mono
          (Nat.le_trans yesGrows.next (Nat.le_trans noGrows.next (Nat.le_succ _)))
      · exact (yesBelow _ (List.mem_singleton.mpr rfl)).mono
          (Nat.le_trans noGrows.next (Nat.le_succ _))
      · exact (noBelow _ (List.mem_singleton.mpr rfl)).mono (Nat.le_succ _)
      · exact Below.fresh (Nat.lt_succ_self _)
    · rcases yesHere with rejected | yesRow
      · exact .inl (rejected.grows noGrows)
      rcases noHere with rejected | noRow
      · exact .inl rejected
      refine .inr fun after grown here => .nativeToBool yesNamed noNamed
        (grown.member (noGrows.member yesRow)) (grown.member noRow) ?_
      rw [select_row]
      exact here
    · intro text member
      rw [List.mem_singleton.mp member]
      exact Below.fresh (Nat.lt_succ_self _)

/-- The gate after both operands are converted. -/
def boolGateTail (kind : Gate) (left right : String) : StateM LowerState String := do
  let key : Zkir.ExpressionKey := ("typed_bool:" ++ kind.opcode, [left, right], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let result ← fresh
  emit (.gate kind [left, right] result)
  let output ← fresh
  emit (.encode result [output])
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

theorem gate_known (kind : Gate) : kind.opcode ∈ ["and", "or", "xor"] := by
  cases kind <;> decide

theorem keeps_boolGateTail (kind : Gate) (left right : String) :
    Keeps clean layout [left, right] (boolGateTail kind left right) := by
  suffices moves : Advances clean layout [left, right] (boolGateTail kind left right) by
    unfold Keeps
    exact ⟨moves, .cached (key := ("typed_bool:" ++ kind.opcode, [left, right], none)) (found := id)
      (miss := do
        let result ← fresh
        emit (.gate kind [left, right] result)
        let output ← fresh
        emit (.encode result [output])
        modify fun state => {state with
          expressions := (("typed_bool:" ++ kind.opcode, [left, right], none), output) ::
            state.expressions}
        pure output)
      (by lookup_shape boolGateTail ("typed_bool:" ++ kind.opcode, [left, right], none))
      (.blind fun _ => rfl) moves⟩
  intro state traced _ below
  cases hit : state.expressions.lookup ("typed_bool:" ++ kind.opcode, [left, right], none) with
  | some output =>
    have run : (boolGateTail kind left right).run state = (output, state) := by
      simp [boolGateTail, hit]
      rfl
    rw [run]
    refine ⟨traced, Grows.refl _, fun text member => ?_⟩
    rw [List.mem_singleton.mp member]
    exact (traced.results _ output (ScalarValidationMeaning.lookup_member hit)).below
  | none =>
    let gate := instruction kind.opcode [("inputs", toJson [left, right]),
      ("output", toJson (freshName state.next))]
    let middle : LowerState := {state with
      next := state.next + 1
      instructions := state.instructions.push gate}
    let raw := instruction "encode" [("input", toJson (freshName state.next)),
      ("outputs", toJson [freshName middle.next])]
    have run : (boolGateTail kind left right).run state = (freshName middle.next, {middle with
        next := middle.next + 1
        instructions := middle.instructions.push raw
        expressions := (("typed_bool:" ++ kind.opcode, [left, right], none), freshName middle.next) ::
          middle.expressions}) := by
      simp only [boolGateTail, StateT.run_bind, StateT.run_get, pure_bind, hit]
      rfl
    rw [run]
    have gateBelow : ∀ name ∈ mentions gate, Below (state.next + 1) name := by
      intro name member
      have shown := mentions_instruction member
      simp only [fieldTexts, List.flatMap_cons, List.flatMap_nil, texts_string, texts_list] at shown
      simp at shown
      rcases shown with rfl | rfl | rfl
      · exact (below _ (by simp)).mono (Nat.le_succ _)
      · exact (below _ (by simp)).mono (Nat.le_succ _)
      · exact Below.fresh (Nat.lt_succ_self _)
    have middleTraced : Traced layout middle :=
      traced.extend gate ⟨_, _, rfl⟩ (Nat.le_succ _) gateBelow [] (by simp)
    have middleGrows : Grows state middle :=
      grows_push gate (Nat.le_succ _) fun _ member => member
    refine ⟨middleTraced.record ⟨_, _, rfl⟩ ?_ (.inr fun after grown here => ?_), middleGrows.trans
      (grows_push raw (Nat.le_succ _) fun _ member => List.mem_cons_of_mem _ member), ?_⟩
    · intro name member
      have shown := mentions_instruction member
      simp only [fieldTexts, List.flatMap_cons, List.flatMap_nil, texts_string, texts_list] at shown
      simp at shown
      rcases shown with rfl | rfl
      · exact Below.fresh (by simp only [middle]; omega)
      · exact Below.fresh (Nat.lt_succ_self _)
    · refine .boolGate (result := freshName state.next) (gate_known kind) ⟨_, rfl⟩ (grown.member ?_) ?_
      · simp [middle, gate]
      · rw [encodeByte_row]
        exact here
    · intro text member
      rw [List.mem_singleton.mp member]
      exact Below.fresh (Nat.lt_succ_self _)

@[keep_rule] theorem keeps_boolGate (kind : Gate) (left right : String) :
    Keeps clean layout [left, right] (lowerBoolGate kind left right) := by
  have shape : lowerBoolGate kind left right = (do
      let left ← lowerNativeToBool left
      let right ← lowerNativeToBool right
      boolGateTail kind left right) := rfl
  rw [shape]
  refine Keeps.bind (by keep) fun first => Keeps.bind (by keep) fun second => ?_
  refine (keeps_boolGateTail kind first second).weaken ?_
  held_names

@[keep_rule] theorem keeps_scalePackedBytes (zeros : Nat) (value : String) :
    Keeps clean layout [value] (scalePackedBytes zeros value) := by
  unfold scalePackedBytes
  keep

theorem keeps_packBytesRecAux (zeros : Nat) (bytes : List String) :
    Keeps clean layout bytes (packBytesRecAux zeros bytes) := by
  induction bytes generalizing zeros clean with
  | nil =>
    rw [packBytesRecAux]
    keep
  | cons byte rest ih =>
    rw [packBytesRecAux]
    split
    · exact (ih _).fewer fun text member => List.mem_cons_of_mem _ member
    · refine Keeps.bind ((ih 0).fewer fun text member => List.mem_cons_of_mem _ member) fun _ => ?_
      keep

@[keep_rule] theorem keeps_packBytes (bytes : List String) :
    Keeps clean layout bytes (packBytes bytes) := by
  unfold packBytes packBytesRec
  split
  · keep
  · exact keeps_packBytesRecAux 0 bytes

@[keep_rule] theorem keeps_toBytes32 (value : String) :
    Keeps clean layout [value] (lowerToBytes32 value) := by
  unfold lowerToBytes32
  keep

@[keep_rule] theorem keeps_bytes32Chunks (values : List String) :
    Keeps clean layout values (bytes32Chunks values) := by
  unfold bytes32Chunks
  split
  · exact Keeps.pure (by held_names)
  · refine Keeps.bind ((keeps_packBytes _).fewer (by held_names)) fun _ => Keeps.pure ?_
    held_names
  · keep

@[keep_rule] theorem keeps_alignedBytes32Fields (values : List String) :
    Keeps clean layout values (alignedBytes32Fields values) := by
  unfold alignedBytes32Fields
  split
  · refine Keeps.bind ((keeps_packBytes _).fewer (by held_names)) fun _ => Keeps.pure ?_
    held_names
  · exact Keeps.pure (by held_names)
  · keep

@[keep_rule] theorem keeps_alignedBytes32Value (source : Expr (.bytes 32)) (values : List String) :
    Keeps clean layout values (alignedBytes32Value source values) := by
  unfold alignedBytes32Value
  keep

@[keep_rule] theorem keeps_byteChunks (length : Nat) (bytes : ByteOperands) :
    Keeps clean layout bytes.values (byteChunks length bytes) := by
  unfold byteChunks
  split
  · keep
  · split
    · keep
    · exact Keeps.mapTexts fun index _ => (keeps_packBytes _).fewer (by held_names)

theorem mapM_length (items : List α) (step : α → StateM LowerState β) (state : LowerState) :
    ((items.mapM step).run state).1.length = items.length := by
  induction items generalizing state with
  | nil => rfl
  | cons item rest ih =>
    rw [List.mapM_cons]
    exact congrArg (· + 1) (ih _)

/-- Packing yields one field per 31 bytes, or the output is rejected. -/
theorem byteChunks_count (length : Nat) (bytes : ByteOperands) (state : LowerState) :
    Rejected ((byteChunks length bytes).run state).2 ∨
      ((byteChunks length bytes).run state).1.length = bytesChunkCount length := by
  unfold byteChunks
  split
  · split
    · exact .inl (rejects _ state)
    · next same => exact .inr (by simpa using same : bytes.values.length = _)
  · split
    · exact .inl (rejects _ state)
    · exact .inr (by rw [mapM_length, List.length_range])

theorem persistentHash_shape (kind : String) (alignment : List Atom) (operands : List String) :
    lowerPersistentHash kind alignment operands = (do
      let output ← cachedRow ("persistent_hash:" ++ kind, operands, none) fun out =>
        instruction "persistent_hash" [("alignment", printed alignment),
          ("inputs", toJson operands), ("output", toJson out)]
      let chunks ← encodeBytes32 output
      pure [chunks.1, chunks.2]) := by
  unfold lowerPersistentHash lowerPersistentHashFresh
  cached_shape ("persistent_hash:" ++ kind, operands, none)

theorem keeps_persistentHash (kind : String) (alignment : List Atom) (operands : List String)
    (same : clean → persistentAlignment layout kind = printed alignment) :
    Keeps clean layout operands (lowerPersistentHash kind alignment operands) := by
  rw [persistentHash_shape]
  refine Keeps.bind (keeps_fixedRow (stem := "persistent_hash") (rest := kind) (by rfl) (by decide)
    (by decide) (fun holds out => by rw [persistentHash_row, same holds]) ?_) fun _ => ?_
  · intro out name member
    have shown := mentions_instruction member
    simp [fieldTexts, texts_string, texts_list] at shown
    grind
  · keep

theorem alignedDigest_shape (algorithm : Digest) (outputLength : Nat) (alignment : List Atom)
    (operands : List String) (key : Zkir.ExpressionKey) :
    lowerAlignedDigest algorithm outputLength alignment operands key = (do
      let output ← cachedRow key fun out => instruction algorithm.opcode [("alignment", printed alignment),
        ("inputs", toJson operands), ("output", toJson out)]
      encodeFixedBytes outputLength output) := by
  unfold lowerAlignedDigest lowerAlignedDigestFresh
  cached_shape key

theorem keeps_alignedDigest (algorithm : Digest) (outputLength : Nat) (alignment : List Atom)
    (operands : List String) (key : Zkir.ExpressionKey)
    (single : compound key = false ∧ position key = 0)
    (reads : clean → ∀ out, keyRow layout key [out] = instruction algorithm.opcode
      [("alignment", printed alignment), ("inputs", toJson operands), ("output", toJson out)]) :
    Keeps clean layout operands
      (lowerAlignedDigest algorithm outputLength alignment operands key) := by
  rw [alignedDigest_shape]
  refine Keeps.bind (keeps_keyRow single.1 single.2 reads ?_) fun _ => ?_
  · intro out name member
    have shown := mentions_instruction member
    simp [fieldTexts, texts_string, texts_list] at shown
    grind
  · keep

theorem digest_known (kind : Digest) : kind.opcode ∈ ["persistent_hash", "sha512", "keccak256"] := by
  cases kind <;> decide

theorem digest_single (algorithm : String)
    (known : algorithm ∈ ["persistent_hash", "sha512", "keccak256"]) (operands : List String)
    (number : Option Nat) : compound (algorithm, operands, number) = false ∧
      position (algorithm, operands, number) = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl
  · plain_key "persistent_hash"
  · plain_key "sha512"
  · plain_key "keccak256"

@[keep_rule] theorem keeps_fixedByteHash (algorithm : Digest) (length outputLength : Nat)
    (value : ByteOperands) :
    Keeps clean layout value.values (lowerFixedByteHash algorithm length outputLength value) := by
  unfold lowerFixedByteHash
  refine Keeps.bindKnown (fact := fun chunks => chunks.length = bytesChunkCount length)
    (keeps_byteChunks length value) (byteChunks_count length value) fun chunks => ?_
  refine (keeps_alignedDigest algorithm outputLength _ chunks.reverse _
    (digest_single algorithm.opcode (digest_known _) _ _) fun packed out => ?_).fewer (by held_names)
  rw [digest_row layout out _ algorithm.opcode (digest_known _), digestAlignment_bytes _ _ _ (by simpa using packed)]
  rfl

theorem keeps_pointDigest (operands : List String) :
    Keeps (operands.length = 5) layout operands
      (lowerAlignedDigest .keccak256 32 pointAlignment operands
        ("keccak256", operands, some 96)) :=
  keeps_alignedDigest _ _ _ _ _ (digest_single _ (by decide) _ _) fun five out => by
    rw [digest_row layout out _ _ (by decide), digestAlignment_point _ five]
    rfl

end Noctium.Verification.ReuseHelpers
