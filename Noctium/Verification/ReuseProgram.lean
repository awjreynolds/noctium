import Noctium.Verification.ReuseLowering

/-! The whole circuit and entrypoint bodies keep the cache trace, so every
cache entry in a compiled program is backed by rows of that program. -/
namespace Noctium.Verification.ReuseProgram

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseHelpers ReuseTactic ReuseLowering

open Noctium.Zkir (Atom Digest Gate Lane WrittenRow)
open Noctium.Backend.Zkir.Internal (lowerInputRead lowerInputRequirement lowerInputRequirements lowerInputReads
  insertAlias insertByteAlias lowerOpaqueBytes lowerOpaqueString lowerBytes rejectLowering
  encodeForeign lowerJubjubScalarFromNative lowerJubjubScalarToNative)
open_native_meaning byteChunkRequirements

variable {layout : String → Json} {inputs : List String} {clean : Prop}

/-- A loop that carries operand names. -/
theorem keeps_loop [Texts β] {items : List α} {step : α → β → StateM LowerState (ForInStep β)}
    (each : ∀ item ∈ items, ∀ value, Keeps clean layout (Texts.texts value ++ inputs)
        (step item value))
    (first : β) : Keeps clean layout (Texts.texts first ++ inputs)
      (ForIn.forIn items first step) := by
  induction items generalizing first with
  | nil => exact Keeps.pure fun text member => .inl (List.mem_append_left _ member)
  | cons item rest ih =>
    rw [List.forIn_cons]
    refine Keeps.bind (each item (by simp) first) fun result => ?_
    cases result with
    | done value => exact Keeps.pure fun text member => .inl (List.mem_append_left _ member)
    | yield value =>
      refine (ih (fun other member => each other (List.mem_cons_of_mem _ member)) value).fewer ?_
      intro text member
      rcases List.mem_append.mp member with new | old
      · exact List.mem_append_left _ new
      · exact List.mem_append_right _ (List.mem_append_right _ old)

/-- Input names start with `%input_`, so the allocator never returns one. -/
def External (text : String) : Prop := ∃ name, text = "%input_" ++ name

theorem External.below {text : String} (external : External text) (next : Nat) :
    Below next text := by
  obtain ⟨name, rfl⟩ := external
  exact Below.source next name

theorem nativeIdentifiers_external (input : Input) :
    ∀ text ∈ input.nativeIdentifiers, External text := by
  intro text member
  unfold Input.nativeIdentifiers at member
  split at member
  · split at member
    · obtain ⟨name, _, rfl⟩ := List.mem_map.mp member
      exact ⟨name, rfl⟩
    · obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
      exact ⟨input.name ++ "_byte_" ++ toString index, by simp only [String.append_assoc]; rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨input.name ++ "_x", by simp only [String.append_assoc]; rfl⟩
    · exact ⟨input.name ++ "_y", by simp only [String.append_assoc]; rfl⟩
  all_goals
    rw [List.mem_singleton.mp member]
    exact ⟨_, rfl⟩

theorem callArgumentIdentifiers_external (input : Input) :
    ∀ text ∈ input.callArgumentIdentifiers, External text := by
  intro text member
  unfold Input.callArgumentIdentifiers at member
  split at member
  · obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
    exact ⟨input.name ++ "_call_chunk_" ++ toString index, by simp only [String.append_assoc]; rfl⟩
  · exact nativeIdentifiers_external input text member

theorem byteChunkRequirements_identifiers (input : Input) (length : Nat) (names : List String) :
    (byteChunkRequirements input length names).map (·.identifier) = names := by
  unfold byteChunkRequirements
  simp only [List.map_map, Function.comp_def]
  exact List.zipIdx_map_fst 0 names

theorem getElem!_external {names : List String} (external : ∀ text ∈ names, External text)
    {index : Nat} (inside : index < names.length) : External names[index]! := by
  rw [getElem!_pos names index inside]
  exact external _ (List.getElem_mem inside)

theorem requirements_external (input : Input) :
    ∀ spec ∈ Native.Input.requirements input, External spec.identifier := by
  intro spec member
  unfold Native.Input.requirements at member
  split at member
  · next length bytes =>
    split at member
    · refine nativeIdentifiers_external input _ ?_
      rw [← byteChunkRequirements_identifiers input length input.nativeIdentifiers]
      exact List.mem_map_of_mem member
    · next unpacked =>
      obtain ⟨index, inside, rfl⟩ := List.mem_map.mp member
      refine getElem!_external (nativeIdentifiers_external input) ?_
      have count : input.nativeIdentifiers.length = length := by
        simp [Input.nativeIdentifiers, bytes, unpacked]
      rw [count]
      exact List.mem_range.mp inside
  · rw [List.mem_singleton.mp member]
    exact ⟨_, rfl⟩
  · obtain ⟨identifier, inside, rfl⟩ := List.mem_map.mp member
    exact nativeIdentifiers_external input identifier inside
  all_goals
    rw [List.mem_singleton.mp member]
    exact ⟨_, rfl⟩

theorem callArgumentRequirements_external (input : Input) :
    ∀ spec ∈ Native.Input.callArgumentRequirements input, External spec.identifier := by
  intro spec member
  unfold Native.Input.callArgumentRequirements at member
  split at member
  · next length _ =>
    refine callArgumentIdentifiers_external input _ ?_
    rw [← byteChunkRequirements_identifiers input length input.callArgumentIdentifiers]
    exact List.mem_map_of_mem member
  · exact requirements_external input spec member

theorem keeps_inputRead (op : Lane) (raw : _root_.Bool) (identifier ty : String)
    (external : External identifier) :
    Keeps clean layout inputs (lowerInputRead op raw identifier ty) := by
  unfold lowerInputRead
  split
  · keep
  · refine keeps_emit _ fun name member => .inr ?_
    have shown := mentions_instruction member
    have none : ReuseSemantics.texts Json.null = Option.none := rfl
    simp [Noctium.Zkir.Row.fields, fieldTexts, texts_string, none] at shown
    exact shown ▸ external.below

theorem keeps_requirements (op : Lane) (raw : _root_.Bool) (specs : List Native.InputRequirement)
    (external : ∀ spec ∈ specs, External spec.identifier) :
    Keeps clean layout inputs (lowerInputRequirements op raw specs) := by
  induction specs generalizing inputs with
  | nil => simp only [lowerInputRequirements]; keep
  | cons spec rest ih =>
    simp only [lowerInputRequirements, lowerInputRequirement]
    have head := external spec (by simp)
    refine Keeps.bind (Keeps.bind (keeps_inputRead _ _ _ _ head) fun _ =>
      (keeps_constrainType _ _).weaken ?_) fun _ => ih fun other member =>
        external other (List.mem_cons_of_mem _ member)
    intro text member
    rw [List.mem_singleton.mp member]
    exact .inr head.below

theorem keeps_inputReads (op : Lane) (raw : _root_.Bool) (names : List String)
    (external : ∀ text ∈ names, External text) :
    Keeps clean layout inputs (lowerInputReads op raw names) := by
  unfold lowerInputReads
  exact Keeps.forIn fun name member _ =>
    Keeps.bind (keeps_inputRead _ _ _ _ (external name member)) fun _ => by keep

theorem keeps_scalarBridge (native : String) (external : External native) (name : String) :
    Keeps clean layout inputs (do
      let scalar ← lowerJubjubScalarFromNative native
      let encoded ← lowerJubjubScalarToNative scalar
      emit (.equal native encoded)
      insertAlias name scalar) := by
  have known : ∀ {names : List String}, ∀ text ∈ [native], text ∈ names ∨
      ∀ next, Below next text := fun text member =>
    .inr (List.mem_singleton.mp member ▸ external.below)
  refine Keeps.bind ((keeps_jubjubFromNative native).weaken known) fun scalar =>
    Keeps.bind (by keep) fun encoded => Keeps.bind ?_ fun _ => by keep
  refine keeps_emit _ fun text member => ?_
  have shown := mentions_instruction member
  simp [Noctium.Zkir.Row.fields, fieldTexts, texts_string] at shown
  rcases shown with rfl | rfl
  · exact .inr external.below
  · exact .inl (by simp [Texts.texts])

theorem keeps_byteInput (input : Input) (raw : _root_.Bool) :
    Keeps clean layout inputs (lowerByteInput input raw) := by
  have named : ∀ {names : List String} (text : String), External text → ∀ other ∈ [text],
      other ∈ names ∨ ∀ next, Below next other := fun text external other member =>
    .inr (List.mem_singleton.mp member ▸ external.below)
  have identifiers := nativeIdentifiers_external input
  obtain ⟨name, ty, visibility, span⟩ := input
  cases ty with
  | bytes length =>
    cases raw with
    | true =>
      simp only [lowerByteInput]
      refine Keeps.bind (keeps_requirements _ _ _ (callArgumentRequirements_external _)) fun _ =>
        (keeps_insertByteAlias _ _).weaken fun text member => .inr ?_
      obtain ⟨spec, inside, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp member)
      exact (callArgumentRequirements_external _ spec inside).below
    | false =>
      simp only [lowerByteInput]
      refine Keeps.bind (keeps_requirements _ _ _ (requirements_external _)) fun _ =>
        (keeps_insertByteAlias _ _).weaken fun text member => .inr ?_
      have inside : text ∈ (Native.Input.requirements ⟨name, .bytes length, visibility, span⟩).map
          (·.identifier) := by
        revert member
        split <;> simp
      obtain ⟨spec, held, rfl⟩ := List.mem_map.mp inside
      exact (requirements_external _ spec held).below
  | jubjubScalar =>
    have external : External ("%input_" ++ name) := ⟨name, rfl⟩
    simp only [lowerByteInput]
    exact Keeps.bind (keeps_inputRead _ _ _ _ external) fun _ => keeps_scalarBridge _ external name
  | jubjubPoint =>
    simp only [lowerByteInput]
    have first := identifiers _ List.mem_cons_self
    have second := identifiers _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine Keeps.bind (keeps_inputReads _ _ _ (by
      intro text member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact first
      · exact second)) fun _ => ?_
    refine Keeps.bind ((keeps_pointFromCoordinates _ _).weaken ?_) fun point => by keep
    intro text member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .inr first.below
    · exact .inr second.below
  | foreign | opaqueBytes | opaqueString =>
    have external : External ("%input_" ++ name) := ⟨name, rfl⟩
    simp only [lowerByteInput]
    exact Keeps.bind (keeps_inputRead _ _ _ _ external) fun _ =>
      (keeps_insertAlias _ _).weaken (named _ external)
  | native | bool | uint =>
    have external : External ("%input_" ++ name) := ⟨name, rfl⟩
    simp only [lowerByteInput]
    exact Keeps.bind (keeps_inputRead _ _ _ _ external) fun _ =>
      (keeps_constrainType _ _).weaken (named _ external)

theorem keeps_bindPublic (values : List String) :
    Keeps clean layout values (bindPublic values) := by
  unfold bindPublic
  refine keeps_emit _ fun name member => ?_
  have shown := mentions_instruction member
  simp [Noctium.Zkir.Row.fields, fieldTexts, texts_string, texts_list] at shown
  rcases shown with rfl | given
  · exact .inr fun next => Below.one next
  · exact .inl given

theorem keeps_bindEach (values : List String) :
    Keeps clean layout values (do for value in values do bindPublic [value]) :=
  Keeps.forIn fun value member _ => Keeps.bind
    ((keeps_bindPublic [value]).weaken fun text same =>
      .inl (List.mem_singleton.mp same ▸ member)) fun _ => by keep

theorem keeps_circuitInput (input : Input) :
    Keeps clean layout inputs (lowerCircuitInput input) := by
  have given : ∀ {names : List String}, ∀ text ∈ input.nativeIdentifiers, text ∈ names ∨
      ∀ next, Below next text := fun text member =>
    .inr (nativeIdentifiers_external input text member).below
  unfold lowerCircuitInput
  split
  · split
    · unfold lowerPublicFixedBytesInputPrefix
      refine Keeps.bind (keeps_byteInput _ _) fun _ => ?_
      split
      · keep
      · exact (keeps_bindPublic _).weaken given
      · keep
    · unfold lowerPublicForeignInputPrefix
      refine Keeps.bind (keeps_byteInput _ _) fun _ => Keeps.bind
        ((keeps_encodeForeign _ _).weaken fun text member => .inr ?_) fun values =>
          (keeps_bindEach values).weaken fun text member => .inl (List.mem_append_left _ member)
      rw [List.mem_singleton.mp member]
      exact fun next => Below.source next _
    · exact Keeps.bind (keeps_byteInput _ _) fun _ => (keeps_bindEach _).weaken given
  · exact keeps_byteInput _ _

theorem keeps_constraints (fab : FabLayouts layout) (constraints : List (Expr .bool)) :
    Keeps True layout inputs (lowerConstraints constraints) := by
  unfold lowerConstraints
  refine Keeps.forIn fun condition _ _ => Keeps.bind
    ((keeps_lowerExpr fab condition).weaken (by simp)) fun value => by keep

theorem keeps_returnFields (fab : FabLayouts layout) (outputs : List Output) :
    Keeps True layout inputs (lowerReturnFields outputs) := by
  unfold lowerReturnFields lowerReturnFieldsFrom
  refine (keeps_loop (inputs := inputs) (fun output _ values => ?_) []).fewer
    (by simp [Texts.texts])
  unfold lowerReturnFieldStep
  refine Keeps.bind ?_ fun _ => ?_
  · unfold lowerReturnPreflight
    split
    · next value _ _ =>
      have shape : discard (lowerBytes value) = (do let _ ← lowerBytes value; pure ()) := rfl
      rw [shape]
      exact Keeps.bind ((keeps_lowerBytes fab value).weaken (by simp)) fun _ => by keep
    · keep
  · split
    · keep
    · refine Keeps.bind ((keeps_loop (inputs := inputs) (fun field _ found => ?_) values).fewer ?_)
        fun _ => by keep
      · exact Keeps.bind ((keeps_lowerExpr fab field).weaken (by simp)) fun value => by keep
      · held_names

/-- The standalone circuit body, from an empty state. -/
theorem keeps_body (fab : FabLayouts layout) (circuit : Circuit) :
    Keeps True layout [] (lowerBody circuit) := by
  unfold lowerBody lowerCircuitInputs
  refine Keeps.bind (Keeps.forIn fun input _ _ =>
    Keeps.bind (keeps_circuitInput input) fun _ => by keep) fun _ =>
    Keeps.bind (keeps_constraints fab _) fun _ =>
        Keeps.bind (keeps_returnFields fab _) fun outputs => ?_
  split
  · exact Keeps.bind ((keeps_bindPublic _).weaken (by held_names)) fun _ => by keep
  · keep

theorem keeps_entrypointAliases (fab : FabLayouts layout) (entry : Entrypoint) :
    Keeps True layout inputs (lowerEntrypointAliases entry) := by
  unfold lowerEntrypointAliases
  refine Keeps.forIn fun output _ _ => ?_
  split
  · next name _ value _ _ =>
    refine Keeps.bind ((keeps_lowerBytes fab value).weaken (by simp)) fun bytes => ?_
    exact Keeps.bind ((keeps_insertByteAlias name bytes).fewer (by held_names)) fun _ => by keep
  · next name value _ _ =>
    refine Keeps.bind ((keeps_lowerOpaqueBytes fab value).weaken (by simp)) fun text => ?_
    exact Keeps.bind ((keeps_insertAlias name text).fewer (by held_names)) fun _ => by keep
  · next name value _ _ =>
    refine Keeps.bind ((keeps_lowerOpaqueString fab value).weaken (by simp)) fun text => ?_
    exact Keeps.bind ((keeps_insertAlias name text).fewer (by held_names)) fun _ => by keep
  · next name _ value _ _ _ _ _ =>
    refine Keeps.bind ((keeps_lowerExpr fab value).weaken (by simp)) fun text => ?_
    exact Keeps.bind ((keeps_insertAlias name text).fewer (by held_names)) fun _ => by keep

/-- A ledger read consumes one transcript value under its optional guard. -/
theorem keeps_publicRead (activity : Option String) (ty name : String) :
    Keeps clean layout (activity.toList) (emit (.input .publicLane activity ty ("%input_" ++ name))) := by
  refine keeps_emit _ fun text member => ?_
  have shown := mentions_instruction member
  cases activity with
  | none =>
    have none : ReuseSemantics.texts Json.null = Option.none := rfl
    simp [Noctium.Zkir.Row.fields, fieldTexts, texts_string, none] at shown
    exact .inr fun next => shown ▸ Below.source next name
  | some guard =>
    simp [Noctium.Zkir.Row.fields, fieldTexts, texts_string] at shown
    rcases shown with rfl | rfl
    · exact .inl (by simp)
    · exact .inr fun next => Below.source next name

theorem keeps_ledgerRead (fab : FabLayouts layout) (read : Impact.Read) :
    Keeps True layout inputs (lowerLedgerRead read) := by
  have source : ∀ {names : List String} (name : String), ∀ text ∈ ["%input_" ++ name],
      text ∈ names ∨ ∀ next, Below next text := fun name text member =>
    .inr fun next => List.mem_singleton.mp member ▸ Below.source next name
  unfold lowerLedgerRead
  refine Keeps.bind (Keeps.forIn fun scalar _ _ => ?_) fun _ => keeps_constraints fab _
  refine Keeps.bind (α := Option String) ?_ fun activity => ?_
  · split
    · keep
    · exact Keeps.bind ((keeps_lowerExpr fab _).weaken (by simp)) fun _ => by keep
  refine Keeps.bind (Keeps.forIn fun binding _ _ => ?_) fun _ => ?_
  · obtain ⟨name, ty⟩ := binding
    have consumed := fun ty => (keeps_publicRead (clean := True) (layout := layout) activity ty
      name).fewer (inputs := Texts.texts activity ++ inputs) fun text member =>
        List.mem_append_left _ member
    refine Keeps.bind ?_ fun _ => by keep
    split
    · exact Keeps.bind (consumed _) fun _ => keeps_scalarBridge _ ⟨name, rfl⟩ scalar.name
    · exact consumed _
    · exact Keeps.bind (consumed _) fun _ => (keeps_constrainType _ _).weaken (source name)
  refine Keeps.bind ?_ fun _ => ?_
  · split
    · refine Keeps.bind (Keeps.mapTexts fun binding _ => ?_) fun values => ?_
      · obtain ⟨name, ty⟩ := binding
        dsimp only
        split
        · exact (keeps_lowerExpr fab _).weaken (by simp)
        · exact Keeps.pure fun text member => source _ text member
      · exact (keeps_insertByteAlias scalar.name ⟨values.reverse, true⟩).fewer (by held_names)
    · keep
  · have chosen : ∀ {names : List String} (name : String) (fallback : Nat),
        Keeps True layout names (match scalar.guard with
          | none => pure ("%input_" ++ name)
          | some guard => lowerExpr
              (.select guard (.ref name : Expr .native) (.native fallback))) := by
      intro names name fallback
      split
      · exact Keeps.pure (source name)
      · exact (keeps_lowerExpr fab _).weaken (by simp)
    split
    · refine Keeps.bind (chosen _ 0) fun x => Keeps.bind (chosen _ 1) fun y =>
        Keeps.bind (by keep) fun point => ?_
      exact Keeps.bind ((keeps_insertAlias scalar.name point).fewer (by held_names))
        fun _ => by keep
    · keep

theorem keeps_ledgerOperations (fab : FabLayouts layout) (plan : Impact.Plan) :
    Keeps True layout inputs (lowerLedgerOperations plan) := by
  unfold lowerLedgerOperations
  split
  case isFalse => exact keeps_reject _
  split
  · exact keeps_reject _
  refine Keeps.forIn fun item _ _ => ?_
  refine Keeps.bind (Keeps.forIn fun fields _ _ => ?_) fun _ => by keep
  refine Keeps.bind (Keeps.mapTexts fun field _ => (keeps_lowerExpr fab field).weaken (by simp))
    fun values => ?_
  unfold bindPublicGuarded
  refine Keeps.bind (Keeps.bind ((keeps_lowerExpr fab _).weaken (by simp)) fun guard => ?_)
    fun _ => by keep
  refine keeps_emit _ fun name member => ?_
  have shown := mentions_instruction member
  simp [Noctium.Zkir.Row.fields, fieldTexts, texts_string, texts_list] at shown
  simp only [Texts.texts]
  grind

/-- The ledger call body, from an empty state. -/
theorem keeps_entrypointBody (fab : FabLayouts layout) (entry : Entrypoint) (plan : Impact.Plan) :
    Keeps True layout [] (lowerEntrypointBody entry plan) := by
  unfold lowerEntrypointBody lowerEntrypointInputs lowerLedgerReads
  refine Keeps.bind (Keeps.forIn fun input _ _ =>
    Keeps.bind (keeps_byteInput input _) fun _ => by keep) fun _ =>
    Keeps.bind (keeps_constraints fab _) fun _ =>
        Keeps.bind (keeps_entrypointAliases fab _) fun _ =>
    Keeps.bind (Keeps.forIn fun read _ _ =>
      Keeps.bind (keeps_ledgerRead fab read) fun _ => by keep) fun _ =>
    Keeps.bind (keeps_constraints fab _) fun _ => Keeps.bind (keeps_ledgerOperations fab _) fun _ =>
    Keeps.bind (keeps_returnFields fab _) fun outputs => ?_
  keep

end Noctium.Verification.ReuseProgram
