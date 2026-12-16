import Noctium.Verification.GenericStateCheckedReadDecode
import Noctium.Verification.ScalarSourceReadTape

namespace Noctium.Verification.GenericStateReadCandidates

open Backend NativeRelation ScalarNormalization
open GenericStateCheckedReadTrace GenericStateInputValues

private theorem readChunk_member (effects : List Effect) (ordinal : Nat)
    (effect : Effect) (metadata : ReadMetadata) (member : effect ∈ effects)
    (produces : ∀ position, metadata ∈ effectReadChunk effect position) :
    metadata ∈ (readChunks effects ordinal).flatten := by
  induction effects generalizing ordinal with
  | nil => cases member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with first | later
    · subst head
      exact List.mem_append_left _ (produces ordinal)
    · exact List.mem_append_right _ (ih _ later)

/-- The source read's destination and type occur in the metadata tape at
its own source effect, even after earlier reads advance the ordinal. -/
theorem readCell_in_readChunks (effects : List Effect) (ordinal : Nat)
    (name destination : String) (ty : Ty)
    (member : Effect.readCell name destination ty ∈ effects) :
    (destination, ty) ∈ (readChunks effects ordinal).flatten := by
  exact readChunk_member effects ordinal _ _ member (by intro; simp [effectReadChunk])

theorem readMap_in_readChunks (effects : List Effect) (ordinal : Nat)
    (name destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (member : Effect.readMap name destination keyTy valueTy key ∈ effects) :
    (destination, valueTy) ∈ (readChunks effects ordinal).flatten := by
  exact readChunk_member effects ordinal _ _ member (by intro; simp [effectReadChunk])

private theorem readChunkWithPagedMarker_member (bindings : List PagedOpaqueBinding)
    (effects : List Effect) (ordinal : Nat) (effect : Effect)
    (metadata : ReadMetadata) (member : effect ∈ effects)
    (produces : ∀ position,
      metadata ∈ (GenericStateGuardTape.effectReadChunkWithPagedMarkers
        bindings effect position).map GenericStateCheckedReadTrace.readMetadata) :
    metadata ∈ (ScalarSourceReadTape.readChunksWithPagedMarkers
      bindings effects ordinal).flatten := by
  induction effects generalizing ordinal with
  | nil => cases member
  | cons head rest ih =>
    simp only [ScalarSourceReadTape.readChunksWithPagedMarkers,
      GenericStateGuardTape.readChunksWithPagedMarkers, List.flatten_cons]
    rcases List.mem_cons.mp member with first | later
    · subst head
      exact List.mem_append_left _ (produces ordinal)
    · exact List.mem_append_right _
        (ih (ordinal + (GenericStateGuardTape.effectReadChunkWithPagedMarkers
          bindings head ordinal).length) later)

private theorem readCell_in_readChunksWithPagedMarkers (bindings : List PagedOpaqueBinding)
    (effects : List Effect) (ordinal : Nat)
    (name destination : String) (ty : Ty)
    (member : Effect.readCell name destination ty ∈ effects) :
    (destination, ty) ∈
      (ScalarSourceReadTape.readChunksWithPagedMarkers bindings effects ordinal).flatten := by
  apply readChunkWithPagedMarker_member bindings effects ordinal _ _ member
  intro position
  change (destination, ty) ∈
    (GenericStateGuardTape.effectReadChunkWithPagedMarkers bindings
      (.readCell name destination ty) position).map
      GenericStateCheckedReadTrace.readMetadata
  apply List.mem_map.mpr
  refine ⟨{name := destination, ty := ty}, ?_, rfl⟩
  simp [GenericStateGuardTape.effectReadChunkWithPagedMarkers,
    GenericStateGuardTape.boundPagedMarkerReadChunk,
    GenericStateCheckedReadTrace.effectReadChunk]

private theorem readMap_in_readChunksWithPagedMarkers (bindings : List PagedOpaqueBinding)
    (effects : List Effect) (ordinal : Nat)
    (name destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (member : Effect.readMap name destination keyTy valueTy key ∈ effects) :
    (destination, valueTy) ∈
      (ScalarSourceReadTape.readChunksWithPagedMarkers bindings effects ordinal).flatten := by
  apply readChunkWithPagedMarker_member bindings effects ordinal _ _ member
  intro position
  change (destination, valueTy) ∈
    (GenericStateGuardTape.effectReadChunkWithPagedMarkers bindings
      (.readMap name destination keyTy valueTy key) position).map
      GenericStateCheckedReadTrace.readMetadata
  apply List.mem_map.mpr
  refine ⟨{name := destination, ty := valueTy}, ?_, rfl⟩
  simp [GenericStateGuardTape.effectReadChunkWithPagedMarkers,
    GenericStateGuardTape.boundPagedMarkerReadChunk,
    GenericStateCheckedReadTrace.effectReadChunk]

/-- A source cell read selects its exact typed candidate from the accepted
plan's post-public reads. The candidate still needs the checked native state
read to authenticate its value. -/
theorem readCell_candidate (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (base decodedValues : EvalEnv) (witness : Assignment)
    (name destination : String) (ty : Ty)
    (accepted : Impact.lower state entry = .ok plan)
    (scope : GuardedScalarReadEffects entry.effectGuards entry.effects.zipIdx)
    (member : Effect.readCell name destination ty ∈ entry.effects)
    (decoded : decodeReads (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs))
      witness = .ok decodedValues)
    (distinct : (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)).Pairwise
      (fun left right => left.name ≠ right.name))
    (fresh : base.lookup destination = none)
    (typed : ty.validate {poseidon2 := true, stateCells := true, stateMaps := true} = .ok ())
    (bounded : (witness ("%input_" ++ destination)).val ≤ Native.sourceMaximum ty) :
    ∃ candidate : ty.Denote,
      (base ++ decodedValues).lookup destination = some (Value.pack ty candidate) ∧
      Canonical ty candidate ∧
      sourceScalar? ty candidate = some (witness ("%input_" ++ destination)) := by
  obtain ⟨inputPlan, prefixAccepted, sourceMember⟩ :=
    ScalarSourceReadTape.lower_read_metadata_with_paged_markers_source_member
      state entry plan accepted scope
  have prefixLength :=
    GenericStateAdmissionPrefix.publicInputPlan_readCount_from entry.circuit.inputs
      {pagedBindings := entry.pagedBindings} inputPlan (by rfl) prefixAccepted
  rw [← prefixLength] at decoded distinct
  obtain ⟨read, readMember, readName, readTy⟩ := sourceMember destination ty
    (readCell_in_readChunksWithPagedMarkers inputPlan.pagedBindings entry.effects
      inputPlan.reads.length name destination ty member)
  subst destination
  subst ty
  exact GenericStateReadEnvironment.read_candidate_from_decoded_reads base
    (plan.reads.drop inputPlan.reads.length) witness decodedValues decoded distinct
    read readMember fresh typed bounded

/-- A source Map read selects its exact typed candidate from the accepted
plan's post-public reads. The candidate still needs the checked native state
read to authenticate its value. -/
theorem readMap_candidate (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (base decodedValues : EvalEnv) (witness : Assignment)
    (name destination : String) (keyTy ty : Ty) (key : Expr keyTy)
    (accepted : Impact.lower state entry = .ok plan)
    (scope : GuardedScalarReadEffects entry.effectGuards entry.effects.zipIdx)
    (member : Effect.readMap name destination keyTy ty key ∈ entry.effects)
    (decoded : decodeReads (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs))
      witness = .ok decodedValues)
    (distinct : (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)).Pairwise
      (fun left right => left.name ≠ right.name))
    (fresh : base.lookup destination = none)
    (typed : ty.validate {poseidon2 := true, stateCells := true, stateMaps := true} = .ok ())
    (bounded : (witness ("%input_" ++ destination)).val ≤ Native.sourceMaximum ty) :
    ∃ candidate : ty.Denote,
      (base ++ decodedValues).lookup destination = some (Value.pack ty candidate) ∧
      Canonical ty candidate ∧
      sourceScalar? ty candidate = some (witness ("%input_" ++ destination)) := by
  obtain ⟨inputPlan, prefixAccepted, sourceMember⟩ :=
    ScalarSourceReadTape.lower_read_metadata_with_paged_markers_source_member
      state entry plan accepted scope
  have prefixLength :=
    GenericStateAdmissionPrefix.publicInputPlan_readCount_from entry.circuit.inputs
      {pagedBindings := entry.pagedBindings} inputPlan (by rfl) prefixAccepted
  rw [← prefixLength] at decoded distinct
  obtain ⟨read, readMember, readName, readTy⟩ := sourceMember destination ty
    (readMap_in_readChunksWithPagedMarkers inputPlan.pagedBindings entry.effects
      inputPlan.reads.length name destination keyTy ty key member)
  subst destination
  subst ty
  exact GenericStateReadEnvironment.read_candidate_from_decoded_reads base
    (plan.reads.drop inputPlan.reads.length) witness decodedValues decoded distinct
    read readMember fresh typed bounded

end Noctium.Verification.GenericStateReadCandidates
