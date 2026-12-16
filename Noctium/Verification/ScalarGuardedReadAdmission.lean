import Noctium.Verification.GuardedReadDescriptorTrace
import Noctium.Verification.ScalarEffectReadFacts
import Noctium.Verification.ScalarGuardedActivityAdmission
import Noctium.Verification.ScalarReadNameAdmission
import Noctium.Verification.ScalarReadTypeAdmission

namespace Noctium.Verification.ScalarGuardedReadAdmission

open Backend GenericStateCheckedReadTrace
open GenericStateInputValues (scalarType?)
open GenericStateCellAdmission (ScalarCellType)
open ScalarGuardedPlanAdmission (ScalarEffect)

private theorem pagedReadChunks_scalar_type (state : List StateDecl)
    (bindings : List PagedOpaqueBinding) (effects : List Effect)
    (ordinal : Nat) (admitted : ∀ effect ∈ effects, ScalarEffect state effect)
    (metadata : GenericStateCheckedReadTrace.ReadMetadata)
    (present : metadata ∈
      (ScalarSourceReadTape.readChunksWithPagedMarkers bindings effects ordinal).flatten) :
    Nonempty (ScalarCellType metadata.2) := by
  induction effects generalizing ordinal metadata with
  | nil => simp [ScalarSourceReadTape.readChunksWithPagedMarkers,
      GenericStateGuardTape.readChunksWithPagedMarkers] at present
  | cons effect rest ih =>
    simp only [ScalarSourceReadTape.readChunksWithPagedMarkers,
      GenericStateGuardTape.readChunksWithPagedMarkers, List.flatten_cons] at present
    rcases List.mem_append.mp present with head | tail
    · have effectAdmitted : ScalarEffect state effect := admitted effect (by simp)
      have headShape : metadata ∈
          GenericStateCheckedReadTrace.effectReadChunk effect ordinal ∨
          metadata ∈ (GenericStateGuardTape.boundPagedMarkerReadChunk
            bindings effect (ordinal +
              (GenericStateCheckedReadTrace.effectReadChunk effect ordinal).length)).map
                GenericStateCheckedReadTrace.readMetadata := by
        simpa [GenericStateGuardTape.effectReadChunkWithPagedMarkers,
          GenericStateCheckedReadTrace.readMetadata, List.mem_append] using head
      rcases headShape with source | marker
      · have sourcePresent : metadata ∈
          (GenericStateCheckedReadTrace.readChunks [effect] ordinal).flatten := by
          change metadata ∈ GenericStateCheckedReadTrace.effectReadChunk effect ordinal at source
          simpa only [GenericStateCheckedReadTrace.readChunks,
            List.flatten_cons, List.flatten_nil, List.append_nil] using source
        exact ScalarReadTypeAdmission.readChunks_scalar_type state [effect] ordinal
          (by
            intro item member
            have same : item = effect := by simpa using member
            subst item
            exact effectAdmitted)
          metadata sourcePresent
      · have boolTy : metadata.2 = .bool := by
          simp only [List.mem_map, GenericStateCheckedReadTrace.readMetadata] at marker
          rcases marker with ⟨read, inMarker, readEq⟩
          have readBool : read.ty = .bool := by
            cases effect with
            | writeMap name keyTy valueTy key value =>
              cases found : bindings.find? (fun binding => binding.pages == name) with
              | none => simp [GenericStateGuardTape.boundPagedMarkerReadChunk, found] at inMarker
              | some binding =>
                simp [GenericStateGuardTape.boundPagedMarkerReadChunk, found] at inMarker
                rcases inMarker with rfl
                rfl
            | _ => simp [GenericStateGuardTape.boundPagedMarkerReadChunk] at inMarker
          have typeEq := congrArg Prod.snd readEq
          change read.ty = metadata.2 at typeEq
          exact typeEq.symm.trans readBool
        rw [boolTy]
        exact ⟨.bool⟩
    · exact ih (ordinal +
        (GenericStateGuardTape.effectReadChunkWithPagedMarkers bindings effect ordinal).length)
        (by
          intro item member
          exact admitted item (List.mem_cons_of_mem effect member)) metadata tail

/-- The actual post-public suffix of an admitted guarded plan has plain,
validated scalar descriptors with distinct names fresh against circuit values. -/
theorem lower_read_admission (state : List StateDecl) (ep : Entrypoint)
    (plan : Impact.Plan) (lowered : Impact.lower state ep = .ok plan)
    (effects : ∀ effect ∈ ep.effects, ScalarEffect state effect) :
    let reads := plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)
    (∀ readSpec ∈ reads, readSpec.components = [] ∧
      (scalarType? readSpec.ty).isSome = _root_.Bool.true ∧
      readSpec.ty.validate
        {poseidon2 := _root_.Bool.true, stateCells := _root_.Bool.true,
         stateMaps := _root_.Bool.true} = .ok ()) ∧
    (∀ readSpec ∈ reads, readSpec.name ∉
      ep.circuit.inputs.map (·.name) ++ ep.circuit.outputs.map (·.name)) ∧
    reads.Pairwise (fun left right => left.name ≠ right.name) := by
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope
    state ep plan lowered effects
  have scalarEffects := ScalarGuardedActivityAdmission.scalar_state_effects_of_admitted
    state ep.effects effects
  have names := ScalarReadNameAdmission.lower_scalar_read_names
    state ep plan lowered scalarEffects scope
  obtain ⟨inputPlan, _prefixAccepted, metadata⟩ :=
    ScalarEffectReadFacts.lower_postPublic_read_metadata state ep plan lowered scope
  obtain ⟨componentInputPlan, componentPrefix, _componentMetadata, components⟩ :=
    GuardedReadDescriptorTrace.lower_post_public_read_components_with_paged_markers
      state ep plan lowered scope
  have sameInputPlan : componentInputPlan = inputPlan :=
    Except.ok.inj (componentPrefix.symm.trans _prefixAccepted)
  subst componentInputPlan
  have readCount : Impact.publicInputReadCount ep.circuit.inputs = inputPlan.reads.length :=
    (GenericStateAdmissionPrefix.publicInputPlan_readCount_from
      ep.circuit.inputs {pagedBindings := ep.pagedBindings} inputPlan rfl _prefixAccepted).symm
  refine ⟨?_, names.1, names.2⟩
  intro readSpec present
  have componentPresent : readSpec ∈ plan.reads.drop inputPlan.reads.length := by
    simpa [readCount] using present
  have readMetadataPresent := List.mem_map_of_mem (f := readMetadata) present
  rw [metadata] at readMetadataPresent
  have supported := pagedReadChunks_scalar_type state inputPlan.pagedBindings
    ep.effects inputPlan.reads.length effects (readMetadata readSpec) readMetadataPresent
  obtain ⟨supported⟩ := supported
  exact ⟨components readSpec componentPresent,
    ScalarReadTypeAdmission.scalarCellType_decoder_and_validation supported⟩

end Noctium.Verification.ScalarGuardedReadAdmission
