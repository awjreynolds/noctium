import Noctium.Verification.ReusePoints

/-! Source names, local bindings and the hash and curve rows cached inside the
expression lowerer. -/
namespace Noctium.Verification.ReuseHelpers

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseCode ReuseKeys
  ReuseTrace
  ReuseTactic

open Noctium.Backend.Zkir.Internal (rejectLowering insertAlias insertByteAlias lowerPersistentHash bytes32Alignment
  nativeFieldAlignment bytes32VectorAlignment nativeFieldVectorAlignment
  lowerAlignedDigest encodeCachedOutputs encodeFreshOutputs encodeForeign selectOperands)

variable {layout : String → Json} {inputs : List String} {clean : Prop}

/-- Renaming source symbols touches no row and no cache entry. -/
theorem rename {state : LowerState} (traced : Traced layout state)
    {aliases : List (String × String)} {byteAliases : List (String × ByteOperands)}
    (named : ∀ name text, (name, text) ∈ aliases → Below state.next text)
    (byteNamed : ∀ name bytes, (name, bytes) ∈ byteAliases →
      ∀ text ∈ bytes.values, Below state.next text) :
    Traced layout {state with aliases, byteAliases} ∧
      Grows state {state with aliases, byteAliases} := by
  have grows : Grows state {state with aliases, byteAliases} :=
    ⟨Nat.le_refl _, ⟨[], by simp⟩, fun _ member => member⟩
  exact ⟨{
    built := traced.built
    rows := traced.rows
    cache := traced.cache.imp (·.grows grows) fun cached key out member =>
      (cached key out member).grows grows
    results := traced.results
    coordinates := traced.coordinates
    coordinateNames := traced.coordinateNames
    aliases := named
    byteAliases := byteNamed }, grows⟩

theorem keeps_reference (name : String) :
    Keeps clean layout inputs (do
      let state ← get
      pure ((state.aliases.lookup name).getD ("%input_" ++ name)) : StateM LowerState String) := by
  unfold Keeps
  refine ⟨?_, .blind fun _ => rfl⟩
  intro state traced _ _
  refine ⟨traced, Grows.refl _, fun text member => ?_⟩
  have same : text = (state.aliases.lookup name).getD ("%input_" ++ name) :=
    List.mem_singleton.mp member
  subst same
  cases hit : state.aliases.lookup name with
  | none => exact Below.source _ _
  | some found => exact traced.aliases name found (ScalarValidationMeaning.lookup_member hit)

theorem keeps_typedReference (name message : String) :
    Keeps clean layout inputs (do
      let state ← get
      match state.aliases.lookup name with
      | some value => pure value
      | none => do
        rejectLowering message
        pure "0x00" : StateM LowerState String) := by
  have rejected := Keeps.bind (clean := clean) (layout := layout) (inputs := inputs)
    (keeps_reject message) fun _ => Keeps.pure (value := "0x00") (by held_names)
  unfold Keeps
  refine ⟨?_, .blind fun state => ?_⟩
  rotate_left
  · cases hit : state.aliases.lookup name <;>
      simp [forget, hit] <;> rfl
  intro state traced sound below
  cases hit : state.aliases.lookup name with
  | none =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hit]
    exact rejected.at state traced sound below
  | some found =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hit]
    refine ⟨traced, Grows.refl _, fun text member => ?_⟩
    rw [List.mem_singleton.mp member]
    exact traced.aliases name found (ScalarValidationMeaning.lookup_member hit)

theorem keeps_byteReference (name message : String) :
    Keeps clean layout inputs (do
      let state ← get
      match state.byteAliases.lookup name with
      | some value => pure value
      | none => do
        rejectLowering message
        pure {values := []} : StateM LowerState ByteOperands) := by
  have rejected := Keeps.bind (clean := clean) (layout := layout) (inputs := inputs)
    (keeps_reject message) fun _ => Keeps.pure (value := ({values := []} : ByteOperands))
      (by held_names)
  unfold Keeps
  refine ⟨?_, .blind fun state => ?_⟩
  rotate_left
  · cases hit : state.byteAliases.lookup name <;>
      simp [forget, hit] <;> rfl
  intro state traced sound below
  cases hit : state.byteAliases.lookup name with
  | none =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hit]
    exact rejected.at state traced sound below
  | some found =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hit]
    exact ⟨traced, Grows.refl _,
      traced.byteAliases name found (ScalarValidationMeaning.lookup_member hit)⟩

/-- Lookups inside a scope happen between its start and its end. -/
private theorem covers_scope {body : StateM LowerState α} (inside : Covers True layout [] body)
    {enter : StateM LowerState γ} {leave : γ → StateM LowerState Unit} (first : Blind enter)
    (last : ∀ saved, Blind (leave saved))
    (entered : ∀ state, Traced layout state → (∀ text ∈ inputs, Below state.next text) →
      Traced layout (enter.run state).2 ∧ Grows state (enter.run state).2)
    (left : ∀ saved state, Grows state ((leave saved).run state).2) :
    Covers clean layout inputs (do
      let saved ← enter
      let result ← body
      leave saved
      pure result) := by
  obtain ⟨code, rfl, covered⟩ := inside
  refine ⟨.step enter first fun saved => code.bind fun result =>
    .step (leave saved) (last saved) fun _ => .done result,
    by simp [Code.run, Code.run_bind], ?_⟩
  intro state traced _ below here found finds
  obtain ⟨start, grows⟩ := entered state traced below
  rcases Code.finds_bind.mp finds with early | late
  · obtain ⟨there, before, after⟩ := covered _ start (.inr trivial) (by simp) here found early
    exact ⟨there, grows.trans before, after.trans (left _ _)⟩
  · exact late.elim

/-- A local binding is in scope for its body and gone afterwards. -/
theorem keeps_scope [Texts α] (name value : String) {body : StateM LowerState α}
    (inside : Keeps True layout [] body) :
    Keeps clean layout [value] (do
      let state ← get
      modify fun current => {current with aliases := (name, value) :: state.aliases}
      let result ← body
      modify fun current => {current with aliases := state.aliases}
      pure result) := by
  have enters : ∀ state, Traced layout state → (∀ text ∈ [value], Below state.next text) →
      Traced layout {state with aliases := (name, value) :: state.aliases} ∧
        Grows state {state with aliases := (name, value) :: state.aliases} :=
    fun state traced below => rename traced (byteAliases := state.byteAliases)
      (fun found text member => by
        rcases List.mem_cons.mp member with same | old
        · cases same; exact below _ (by simp)
        · exact traced.aliases found text old) traced.byteAliases
  unfold Keeps at inside ⊢
  refine ⟨?_, covers_scope inside.2 (leave := fun saved => modify fun current =>
      {current with aliases := saved})
    (enter := fun state => (state.aliases, {state with aliases := (name, value) :: state.aliases}))
    (fun _ => rfl) (fun _ _ => rfl) enters
    (by exact fun _ state =>
      ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => member⟩)⟩
  intro state traced sound below
  have entered := enters state traced below
  obtain ⟨final, grows, names⟩ := inside.1 _ entered.1 (.inr trivial) (by simp)
  have left := rename final (aliases := state.aliases)
    (byteAliases := (body.run {state with aliases := (name, value) :: state.aliases}).2.byteAliases)
    (fun found text member => (traced.aliases found text member).mono grows.next) final.byteAliases
  exact ⟨left.1, (entered.2.trans grows).trans left.2, names⟩

theorem keeps_byteScope [Texts α] (name : String) (value : ByteOperands)
    {body : StateM LowerState α} (inside : Keeps True layout [] body) :
    Keeps clean layout value.values (do
      let state ← get
      modify fun current => {current with byteAliases := (name, value) :: state.byteAliases}
      let result ← body
      modify fun current => {current with byteAliases := state.byteAliases}
      pure result) := by
  have enters : ∀ state, Traced layout state → (∀ text ∈ value.values, Below state.next text) →
      Traced layout {state with byteAliases := (name, value) :: state.byteAliases} ∧
        Grows state {state with byteAliases := (name, value) :: state.byteAliases} :=
    fun state traced below => rename traced (aliases := state.aliases) traced.aliases
      fun found bytes member => by
        rcases List.mem_cons.mp member with same | old
        · cases same; exact below
        · exact traced.byteAliases found bytes old
  unfold Keeps at inside ⊢
  refine ⟨?_, covers_scope inside.2 (leave := fun saved => modify fun current =>
      {current with byteAliases := saved})
    (enter := fun state =>
      (state.byteAliases, {state with byteAliases := (name, value) :: state.byteAliases}))
    (fun _ => rfl) (fun _ _ => rfl) enters
    (by exact fun _ state =>
      ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => member⟩)⟩
  intro state traced sound below
  have entered := enters state traced below
  obtain ⟨final, grows, names⟩ := inside.1 _ entered.1 (.inr trivial) (by simp)
  have left := rename final
    (aliases := (body.run {state with byteAliases := (name, value) :: state.byteAliases}).2.aliases)
    (byteAliases := state.byteAliases) final.aliases
    (fun found bytes member text shown =>
      (traced.byteAliases found bytes member text shown).mono grows.next)
  exact ⟨left.1, (entered.2.trans grows).trans left.2, names⟩

@[keep_rule] theorem keeps_insertAlias (name value : String) :
    Keeps clean layout [value] (insertAlias name value) := by
  unfold Keeps insertAlias
  refine ⟨?_, .blind fun _ => rfl⟩
  intro state traced _ below
  have entered := rename traced (aliases := (name, value) :: state.aliases)
    (byteAliases := state.byteAliases) (fun found text member => by
      rcases List.mem_cons.mp member with same | old
      · cases same; exact below _ (by simp)
      · exact traced.aliases found text old) traced.byteAliases
  exact ⟨entered.1, entered.2, fun text member => absurd member List.not_mem_nil⟩

@[keep_rule] theorem keeps_insertByteAlias (name : String) (value : ByteOperands) :
    Keeps clean layout value.values (insertByteAlias name value) := by
  unfold Keeps insertByteAlias
  refine ⟨?_, .blind fun _ => rfl⟩
  intro state traced _ below
  have entered := rename traced (aliases := state.aliases)
    (byteAliases := (name, value) :: state.byteAliases) traced.aliases (fun found bytes member => by
      rcases List.mem_cons.mp member with same | old
      · cases same; exact below
      · exact traced.byteAliases found bytes old)
  exact ⟨entered.1, entered.2, fun text member => absurd member List.not_mem_nil⟩

/-- An operation written another way keeps the trace too. -/
theorem keeps_shaped [Texts α] {operation shape : StateM LowerState α}
    (keeps : Keeps clean layout inputs shape) (same : operation = shape) :
    Keeps clean layout inputs operation := same ▸ keeps

theorem keeps_hashRow (op : String) (known : op ∈ ["hash_to_curve", "transient_hash"])
    (operands : List String) : Keeps clean layout operands (cachedRow (op, operands, none)
      fun out => instruction op [("inputs", toJson operands), ("output", toJson out)]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl
  · exact keeps_plainRow (stem := "hash_to_curve") (by decide) (by decide)
      (fun _ out => hashToCurve_row layout out operands) (by list_names)
  · exact keeps_plainRow (stem := "transient_hash") (by decide) (by decide)
      (fun _ out => transientHash_row layout out operands) (by list_names)

theorem keeps_jubjubGeneratorRow (scalar : String) :
    Keeps clean layout [scalar] (cachedRow ("ec_mul_generator", [scalar], none) fun out =>
      instruction "ec_mul_generator" [("scalar", toJson scalar), ("output", toJson out)]) :=
  keeps_plainRow (stem := "ec_mul_generator") (by decide) (by decide)
    (fun _ out => jubjubGenerator_row layout scalar out) (by row_names)

theorem keeps_jubjubMulRow (point scalar : String) :
    Keeps clean layout [point, scalar] (cachedRow ("ec_mul", [point, scalar], none) fun out =>
      instruction "ec_mul" [("a", toJson point), ("scalar", toJson scalar),
        ("output", toJson out)]) :=
  keeps_plainRow (stem := "ec_mul") (by decide) (by decide)
    (fun _ out => jubjubMul_row layout point scalar out) (by row_names)

@[keep_rule] theorem keeps_hash32 (operands : List String) :
    Keeps clean layout operands (lowerPersistentHash "bytes32" bytes32Alignment operands) :=
  keeps_persistentHash _ _ _ fun _ => alignment_bytes32 layout

@[keep_rule] theorem keeps_hashNative (operands : List String) : Keeps clean layout operands
    (lowerPersistentHash "native-field" nativeFieldAlignment operands) :=
  keeps_persistentHash _ _ _ fun _ => alignment_nativeField layout

@[keep_rule] theorem keeps_hash32Vector (count : Nat) (operands : List String) :
    Keeps clean layout operands (lowerPersistentHash ("bytes32-vector:" ++ toString count)
      (bytes32VectorAlignment count) operands) :=
  keeps_persistentHash _ _ _ fun _ => alignment_bytes32Vector layout count

@[keep_rule] theorem keeps_hashNativeVector (count : Nat) (operands : List String) :
    Keeps clean layout operands (lowerPersistentHash ("native-field-vector:" ++ toString count)
      (nativeFieldVectorAlignment count) operands) :=
  keeps_persistentHash _ _ _ fun _ => alignment_nativeVector layout count

theorem keeps_sha512Fab (fingerprint : String) (alignment : Json) (operands : List String)
    (same : clean → layout ("fab:" ++ fingerprint) = alignment) :
    Keeps clean layout operands (lowerAlignedDigest "sha512" 64 alignment operands
      ("sha512_fab:" ++ fingerprint, operands, none)) := by
  refine keeps_alignedDigest _ _ _ _ _ ?_ fun holds out => ?_
  · tagged_key "sha512_fab" fingerprint
  · rw [sha512Fab_row, same holds]

theorem keeps_keccak256Fab (fingerprint : String) (alignment : Json) (operands : List String)
    (same : clean → layout ("fab:" ++ fingerprint) = alignment) :
    Keeps clean layout operands (lowerAlignedDigest "keccak256" 32 alignment operands
      ("keccak256_fab:" ++ fingerprint, operands, none)) := by
  refine keeps_alignedDigest _ _ _ _ _ ?_ fun holds out => ?_
  · tagged_key "keccak256_fab" fingerprint
  · rw [keccak256Fab_row, same holds]

/-- Every encoded group has one name per key. -/
theorem encodeCachedOutputs_length (opcode inputField : String) (value : Json)
    (keys : List Zkir.ExpressionKey) (state : LowerState) :
    ((encodeCachedOutputs opcode inputField value keys).run state).1.length = keys.length := by
  by_cases hit : (keys.map fun key => state.expressions.lookup key).all Option.isSome
  · have run : ((encodeCachedOutputs opcode inputField value keys).run state).1 =
        (keys.map fun key => state.expressions.lookup key).filterMap id := by
      simp only [encodeCachedOutputs, StateT.run_bind, StateT.run_get, pure_bind, hit, ite_true]
      rfl
    rw [run]
    clear run
    induction keys with
    | nil => rfl
    | cons key rest ih =>
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hit
      obtain ⟨found, held⟩ := Option.isSome_iff_exists.mp hit.1
      rw [List.map_cons, held, List.filterMap_cons_some (by rfl), List.length_cons, ih hit.2]
      rfl
  · simp only [encodeCachedOutputs, StateT.run_bind, StateT.run_get, pure_bind, hit]
    change ((encodeFreshOutputs opcode inputField value keys).run state).1.length = _
    simp only [encodeFreshOutputs, StateT.run_bind, fresh_names]
    change (List.map _ (List.range keys.length)).length = _
    simp

theorem encodePoint_five (value : String) (state : LowerState) :
    ((encodeForeign (.point .secp256k1) value).run state).1.length = 5 := by
  unfold encodeForeign
  rw [encodeCachedOutputs_length]
  rfl

theorem keeps_selectChunks (bit : String) (yes no : List String) :
    Keeps clean layout (bit :: yes ++ no)
      ((yes.zip no).mapM fun (yes, no) => selectOperands bit yes no) := by
  refine Keeps.mapTexts fun item member => ?_
  have parts := List.of_mem_zip (a := item.1) (b := item.2) member
  refine (keeps_select bit item.1 item.2).weaken ?_
  grind

end Noctium.Verification.ReuseHelpers
