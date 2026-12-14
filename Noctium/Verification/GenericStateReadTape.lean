import Noctium.Verification.GenericStateCheckedReadTrace
import Noctium.Verification.GenericStateAdmission
import Noctium.Verification.GuardedEffectPrefix

namespace Noctium.Verification.GenericStateReadTape
open Backend

private def absenceName (ordinal : Nat) : String := s!"_noctium_absence_{ordinal}"

/-- Read metadata contributed by one actual source effect. The ordinal is the
current production read count, including the public-input prefix. -/
def effectReadChunk (effect : Effect) (ordinal : Nat) : List Impact.Read :=
  match effect with
  | .readCell _ destination ty => [{name := destination, ty}]
  | .requireAbsent .. =>
    [{name := absenceName ordinal, ty := .bool}]
  | _ => []

/-- One chunk per source effect, preserving empty chunks and exact ordinals. -/
def readChunks : List Effect → Nat → List (List Impact.Read)
  | [], _ => []
  | effect :: rest, ordinal =>
    let chunk := effectReadChunk effect ordinal
    chunk :: readChunks rest (ordinal + chunk.length)

/-- A successful write to a bound pages Map adds its exact marker descriptor.
This shape is kept separate from the ordinary scalar read tape because the
source read recorder does not treat the marker check as a source read. -/
theorem boundPagedMapWrite_marker_metadata (state : List StateDecl)
    (name : String) (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (before after : Impact.Plan)
    (bound : before.pagedBindings.find? (fun binding => binding.pages == name) ≠ none)
    (accepted : Impact.appendEffectWithActivity state
      (.writeMap name keyTy valueTy key value) none before = .ok after) :
    GenericStateCheckedReadTrace.planReadMetadata after =
      GenericStateCheckedReadTrace.planReadMetadata before ++
        [("_noctium_paged_marker_" ++ toString before.reads.length, .bool)] := by
  obtain ⟨raw, appended, _, readsSame⟩ :=
    GuardedEffectPrefix.appendEffectWithActivity_none_result state
      (.writeMap name keyTy valueTy key value) before after accepted
  obtain ⟨_, _, _, _, _, _, _, markerReads, _, _⟩ :=
    Impact.appendEffect_pagedMapWrite_operation_shape state name keyTy valueTy key value
      before raw bound appended
  change after.reads.map GenericStateCheckedReadTrace.readMetadata =
    before.reads.map GenericStateCheckedReadTrace.readMetadata ++
      [("_noctium_paged_marker_" ++ toString before.reads.length, .bool)]
  rw [readsSame, markerReads]
  simp [GenericStateCheckedReadTrace.readMetadata, List.map_append]
  rfl

/-- The accepted guarded plan preserves read names and types in source order.
The source-instrumentation chunks above describe only its legacy scalar records;
production descriptors also carry guards, provenance and components. -/
theorem lower_read_metadata (state : List StateDecl) (ep : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state ep = .ok plan)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffects
      ep.effectGuards ep.effects.zipIdx)
    (noPagedMapWrites : ∀ inputPlan,
      Impact.publicInputPlan ep.circuit.inputs
        {pagedBindings := ep.pagedBindings} = .ok inputPlan →
      GenericStateCheckedReadTrace.MapWriteTargetsDisjoint
        inputPlan.pagedBindings ep.effects) :
    ∃ inputPlan,
      Impact.publicInputPlan ep.circuit.inputs
        {pagedBindings := ep.pagedBindings} = .ok inputPlan ∧
      GenericStateCheckedReadTrace.planReadMetadata plan =
        GenericStateCheckedReadTrace.planReadMetadata inputPlan ++
        (GenericStateCheckedReadTrace.readChunks ep.effects
          inputPlan.reads.length).flatten := by
  obtain ⟨boundaries, _, lowered, _, _⟩ :=
    GenericStateAdmission.lower_guarded_trace state ep plan accepted
  exact GenericStateCheckedReadTrace.lowerWithEffectBoundaries_guarded_read_metadata
    state ep plan boundaries lowered scope noPagedMapWrites

end Noctium.Verification.GenericStateReadTape
