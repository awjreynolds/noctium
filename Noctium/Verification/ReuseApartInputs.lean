import Noctium.Verification.ReuseApart
import Noctium.Verification.ReuseSites

/-! A whole accepted circuit and its build without reuse. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers ReuseFrame ReuseNarrow ReuseLowering ReuseProgram
  ReuseCompiled ReuseSites ReuseShipped

open Noctium.Zkir (Atom Digest Gate Lane WrittenRow)
open Noctium.Backend.Zkir.Internal (lowerInputRead lowerInputRequirement lowerInputRequirements lowerInputReads
  insertAlias insertByteAlias lowerOpaqueBytes lowerOpaqueString lowerBytes rejectLowering
  encodeForeign lowerJubjubScalarFromNative lowerJubjubScalarToNative)

variable {layout : String → Json} {env : TypeEnv} {caps : Capabilities}
  {context : Pairs → LowerState → Prop} {start : LowerState → Prop}

section Inputs

/-- Name a value on both sides. -/
@[twin_rule] theorem twin_insertAlias (name first second : String) : Twin layout Anywhere
    (One first second) (insertAlias name first) (insertAlias name second) := by
  intro one two pairs _ traced matched holds
  have link := holds pairs one (List.Subset.refl _) (.refl _)
  obtain ⟨after, grows⟩ := rename traced (aliases := (name, first) :: one.aliases)
    (byteAliases := one.byteAliases) (fun found text member => by
      rcases List.mem_cons.mp member with same | old
      · cases same; exact (link.below matched).1
      · exact traced.aliases found text old) traced.byteAliases
  exact ⟨pairs, List.Subset.refl _, after, grows,
    matched.scoped (.cons ⟨rfl, link⟩ matched.aliases) matched.byteAliases, trivial⟩

@[twin_rule] theorem twin_insertByteAlias (name : String) (first second : ByteOperands) :
    Twin layout Anywhere (Operand first second) (insertByteAlias name first)
      (insertByteAlias name second) := by
  intro one two pairs _ traced matched holds
  have link := holds pairs one (List.Subset.refl _) (.refl _)
  obtain ⟨after, grows⟩ := rename traced (aliases := one.aliases)
    (byteAliases := (name, first) :: one.byteAliases) traced.aliases fun found bytes member => by
      rcases List.mem_cons.mp member with same | old
      · cases same
        exact fun text held => have ⟨_, _, pair⟩ := link.2.partner held; (pair.below matched).1
      · exact traced.byteAliases found bytes old
  exact ⟨pairs, List.Subset.refl _, after, grows,
    matched.scoped matched.aliases (.cons ⟨rfl, link⟩ matched.byteAliases), trivial⟩

/-- An input keeps its name on both sides, and no row allocates it. -/
theorem linked_external {pairs : Pairs} {name : String} (external : External name) :
    Linked pairs name name := .quiet _ (not_named external.below)

theorem twin_inputRead (op : Lane) (raw : _root_.Bool) (name ty : String)
    (external : External name) : Twin layout Anywhere context (lowerInputRead op raw name ty)
      (lowerInputRead op raw name ty) := by
  unfold lowerInputRead
  split
  · exact Twin.pure fun _ _ _ => trivial
  · refine Twin.emitted fun pairs _ _ => .cons (.constant _ _) (.cons (.constant _ _)
      (.cons (.text (linked_external external)) .nil))

theorem twin_requirements (op : Lane) (raw : _root_.Bool) :
    ∀ {specs : List Native.InputRequirement} {context : Pairs → LowerState → Prop},
      (∀ spec ∈ specs, External spec.identifier) →
        Twin layout Anywhere context (lowerInputRequirements op raw specs)
          (lowerInputRequirements op raw specs)
  | [], _, _ => Twin.pure fun _ _ _ => trivial
  | spec :: rest, _, external => by
    unfold lowerInputRequirements lowerInputRequirement
    refine Twin.bind (Twin.bind (twin_inputRead op raw _ _ (external spec (by simp))) fun _ _ =>
      (twin_constrainType _).weaken fun _ _ _ => linked_external (external spec (by simp)))
      fun _ _ => (twin_requirements op raw fun other member =>
        external other (List.mem_cons_of_mem _ member))

theorem twin_inputReads (op : Lane) (raw : _root_.Bool) (names : List String)
    (external : ∀ name ∈ names, External name) : Twin layout Anywhere context
      (lowerInputReads op raw names) (lowerInputReads op raw names) := by
  unfold lowerInputReads
  have twin := Twin.forPairs (layout := layout) (context := context)
    (step := fun name _ => do
      lowerInputRead op raw name
      pure (ForInStep.yield PUnit.unit))
    (other := fun name _ => do
      lowerInputRead op raw name
      pure (ForInStep.yield PUnit.unit)) (names.map fun name => (name, name))
    fun pair member => by
      obtain ⟨name, inside, rfl⟩ := List.mem_map.mp member
      exact Twin.bind (twin_inputRead op raw name _ (external name inside)) fun _ _ =>
        Twin.pure fun _ _ _ => trivial
  simpa [Function.comp_def] using twin


theorem linked_externals {pairs : Pairs} : ∀ {names : List String},
    (∀ name ∈ names, External name) → Each (Linked pairs) names names
  | [], _ => .nil
  | _ :: _, external => .cons (linked_external (external _ (by simp)))
      (linked_externals fun name member => external name (List.mem_cons_of_mem _ member))

theorem twin_scalarBridge (native : String) (external : External native) (name : String) :
    Twin layout Anywhere context (do
      let scalar ← lowerJubjubScalarFromNative native
      let encoded ← lowerJubjubScalarToNative scalar
      emit (.equal native encoded)
      insertAlias name scalar) (do
      let scalar ← ReuseFree.lowerJubjubScalarFromNative native
      let encoded ← ReuseFree.lowerJubjubScalarToNative scalar
      emit (.equal native encoded)
      insertAlias name scalar) := by
  refine Twin.weaken (needed := One native native) ?_ fun _ _ _ => linked_external external
  twin

theorem twin_byteInput (input : Input) (raw : _root_.Bool) : Twin layout Anywhere context
    (lowerByteInput input raw) (ReuseFree.lowerByteInput input raw) := by
  have identifiers := nativeIdentifiers_external input
  obtain ⟨name, ty, visibility, span⟩ := input
  cases ty with
  | bytes length =>
    cases raw with
    | true =>
      simp only [lowerByteInput, ReuseFree.lowerByteInput]
      refine Twin.bind (twin_requirements _ _ (callArgumentRequirements_external _)) fun _ _ =>
        (twin_insertByteAlias _ _ _).weaken fun _ _ _ => ⟨rfl, ?_⟩
      refine linked_externals fun text member => ?_
      obtain ⟨spec, inside, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp member)
      exact callArgumentRequirements_external _ spec inside
    | false =>
      simp only [lowerByteInput, ReuseFree.lowerByteInput]
      refine Twin.bind (twin_requirements _ _ (requirements_external _)) fun _ _ =>
        (twin_insertByteAlias _ _ _).weaken fun _ _ _ => ⟨rfl, ?_⟩
      refine linked_externals fun text member => ?_
      have inside : text ∈ (Native.Input.requirements ⟨name, .bytes length, visibility, span⟩).map
          (·.identifier) := by
        revert member
        split <;> simp
      obtain ⟨spec, held, rfl⟩ := List.mem_map.mp inside
      exact requirements_external _ spec held
  | jubjubScalar =>
    have external : External ("%input_" ++ name) := ⟨name, rfl⟩
    have head : (Input.nativeIdentifiers ⟨name, .jubjubScalar, visibility, span⟩).head! =
        "%input_" ++ name := rfl
    simp only [lowerByteInput, ReuseFree.lowerByteInput, head]
    exact Twin.bind (twin_inputRead _ _ _ _ external) fun _ _ =>
      twin_scalarBridge _ external name
  | jubjubPoint =>
    simp only [lowerByteInput, ReuseFree.lowerByteInput]
    have first := identifiers _ List.mem_cons_self
    have second := identifiers _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine Twin.bind (twin_inputReads _ _ _ (by
      intro text member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact first
      · exact second)) fun _ _ => ?_
    exact Twin.bind (twin_pointFromCoordinates.weaken fun _ _ _ =>
      ⟨linked_external first, linked_external second⟩) fun _ _ => by twin
  | foreign | opaqueBytes | opaqueString =>
    have external : External ("%input_" ++ name) := ⟨name, rfl⟩
    simp only [lowerByteInput, ReuseFree.lowerByteInput]
    exact Twin.bind (twin_inputRead _ _ _ _ external) fun _ _ =>
      (twin_insertAlias _ _ _).weaken fun _ _ _ => linked_external external
  | native | bool | uint =>
    have external : External ("%input_" ++ name) := ⟨name, rfl⟩
    simp only [lowerByteInput, ReuseFree.lowerByteInput]
    exact Twin.bind (twin_inputRead _ _ _ _ external) fun _ _ =>
      (twin_constrainType _).weaken fun _ _ _ => linked_external external

/-- Run one step for each item of two paired lists. -/
theorem twin_bindEach (firsts seconds : List String) : Twin layout Anywhere (Many firsts seconds)
    (do for value in firsts do bindPublic [value])
    (do for value in seconds do bindPublic [value]) := by
  refine Twin.given (fun _ _ held => Each.length held) fun same => ?_
  have steps := Twin.forPairs (layout := layout) (context := Many firsts seconds)
    (step := fun value _ => do
      bindPublic [value]
      pure (ForInStep.yield PUnit.unit))
    (other := fun value _ => do
      bindPublic [value]
      pure (ForInStep.yield PUnit.unit)) (firsts.zip seconds) fun pair member =>
    Twin.bind ((twin_bindPublic _ _).weaken fun _ _ held =>
      .cons (linked_zip held pair member) .nil) fun _ _ => Twin.pure fun _ _ _ => trivial
  rwa [List.map_fst_zip (by omega), List.map_snd_zip (by omega)] at steps

theorem Twin.forSame {step other : α → StateM LowerState Unit} (items : List α)
    (steps : ∀ item ∈ items, Twin layout Anywhere context (step item) (other item)) :
    Twin layout Anywhere context (do for item in items do step item)
      (do for item in items do other item) := by
  have twin := Twin.forPairs (layout := layout) (context := context)
    (step := fun item _ => do
      step item
      Pure.pure (ForInStep.yield PUnit.unit))
    (other := fun item _ => do
      other item
      Pure.pure (ForInStep.yield PUnit.unit))
    (items.map fun item => (item, item)) fun pair member => by
    obtain ⟨item, inside, rfl⟩ := List.mem_map.mp member
    exact Twin.bind (steps item inside) fun _ _ => Twin.pure fun _ _ _ => trivial
  simpa [Function.comp_def] using twin

theorem twin_circuitInput (input : Input) : Twin layout Anywhere context
    (lowerCircuitInput input) (ReuseFree.lowerCircuitInput input) := by
  have given := fun pairs => linked_externals (pairs := pairs) (nativeIdentifiers_external input)
  unfold lowerCircuitInput ReuseFree.lowerCircuitInput
  split
  · split
    · unfold lowerPublicFixedBytesInputPrefix ReuseFree.lowerPublicFixedBytesInputPrefix
      refine Twin.bind (twin_byteInput _ _) fun _ _ => ?_
      split
      · twin
      · exact (twin_bindPublic _ _).weaken fun _ _ _ => given _
      · twin
    · unfold lowerPublicForeignInputPrefix ReuseFree.lowerPublicForeignInputPrefix
      refine Twin.bind (twin_byteInput _ _) fun _ _ => Twin.bind
        ((twin_encodeForeign _).weaken fun _ _ _ => linked_external ⟨_, rfl⟩) fun _ _ =>
          (twin_bindEach _ _).weaken fun _ _ held => held.1
    · exact Twin.bind (twin_byteInput _ _) fun _ _ =>
        (twin_bindEach _ _).weaken fun _ _ _ => given _
  · exact twin_byteInput _ _

end Inputs

end Noctium.Verification.ReuseTwin
