import Noctium.Verification.GenericStateConverseSource
import Noctium.Verification.GenericStateReadAssignment
import Noctium.Verification.GenericStateAliases
import Noctium.Verification.ScalarEntrypointSeedFrame

namespace Noctium.Verification.GenericStateConverseInputAdmission
open Backend NativeRelation ScalarNormalization

/-- Source-derived state reads extend the relation assignment without
changing the canonical admission of declared circuit inputs. -/
theorem assign_preserves_canonical_inputs (state : List StateDecl)
    (entry : Entrypoint) (plan : Impact.Plan) (ctx : EvalContext)
    (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × Scalar))
    (values : EvalEnv) (inputs : Assignment)
    (admitted : CanonicalInputs entry.circuit values inputs)
    (accepted : Impact.lower state entry = .ok plan)
    (effects : ∀ effect ∈ entry.effects,
      ScalarGuardedPlanAdmission.ScalarEffect state effect)
    (instrumented : ScalarSourceReadTape.sourceReadInputs ctx entry.effectGuards
      entry.effects.zipIdx (Impact.publicInputReadCount entry.circuit.inputs)
      before = .ok (entries, after)) :
    CanonicalInputs entry.circuit values
      (GenericStateReadAssignment.assign inputs entries) := by
  refine ⟨admitted.unique, admitted.declared, admitted.complete, ?_⟩
  intro input member value found
  rw [GenericStateReadAssignment.assign_circuit_input state entry plan ctx
    before after entries inputs input member accepted effects instrumented]
  exact admitted.binding input member value found

/-- The actual combined input alias list starts with a typed source input
environment under the constructed relation assignment. -/
theorem initial_typed_from_source_reads (state : List StateDecl)
    (entry : Entrypoint) (plan : Impact.Plan) (ctx : EvalContext)
    (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × Scalar))
    (values : EvalEnv) (inputs : Assignment) (hash : Hash)
    (admitted : CanonicalInputs entry.circuit values inputs)
    (accepted : Impact.lower state entry = .ok plan)
    (effects : ∀ effect ∈ entry.effects,
      ScalarGuardedPlanAdmission.ScalarEffect state effect)
    (instrumented : ScalarSourceReadTape.sourceReadInputs ctx entry.effectGuards
      entry.effects.zipIdx (Impact.publicInputReadCount entry.circuit.inputs)
      before = .ok (entries, after)) :
    TypedEnvironment hash (GenericStateReadAssignment.assign inputs entries)
      (GenericStateCircuitParts.entrypointSeedAliases entry plan) values
      (entry.circuit.inputs.map (fun input => (input.name, input.ty))) := by
  exact ScalarEntrypointSeedFrame.entrypointSeedAliases_typedEnvironment
    entry plan hash values (GenericStateReadAssignment.assign inputs entries)
    (assign_preserves_canonical_inputs state entry plan ctx before after entries
      values inputs admitted accepted effects instrumented)

end Noctium.Verification.GenericStateConverseInputAdmission
