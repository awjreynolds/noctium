import Noctium.Verification.GenericStateCheckedReadTrace
import Noctium.Verification.GenericStateAdmission
import Noctium.Verification.GuardedEffectPrefix

namespace Noctium.Verification.GenericStateReadTape
open Backend

/-- The accepted guarded plan preserves read names and types in source order.
Production descriptors also carry guards, provenance and components. -/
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
