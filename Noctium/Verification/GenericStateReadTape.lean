import Noctium.Verification.GenericStateCheckedReadTrace
import Noctium.Verification.GenericStateAdmission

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

/-- The accepted guarded plan preserves read names and types in source order.
The source-instrumentation chunks above describe only its legacy scalar records;
production descriptors also carry guards, provenance and components. -/
theorem lower_read_metadata (state : List StateDecl) (ep : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state ep = .ok plan)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffects
      ep.effectGuards ep.effects.zipIdx) :
    ∃ inputPlan,
      Impact.publicInputPlan ep.circuit.inputs {} = .ok inputPlan ∧
      GenericStateCheckedReadTrace.planReadMetadata plan =
        GenericStateCheckedReadTrace.planReadMetadata inputPlan ++
        (GenericStateCheckedReadTrace.readChunks ep.effects
          inputPlan.reads.length).flatten := by
  obtain ⟨boundaries, _, lowered, _, _⟩ :=
    GenericStateAdmission.lower_guarded_trace state ep plan accepted
  exact GenericStateCheckedReadTrace.lowerWithEffectBoundaries_guarded_read_metadata
    state ep plan boundaries lowered scope

end Noctium.Verification.GenericStateReadTape
