import Noctium.Verification.GenericStateConverseInputAdmission
import Noctium.Verification.GenericStateAdmission
import Noctium.Verification.GenericStateOutputCompleteness
import Noctium.Verification.ScalarEntrypointSeedFrame
import Noctium.Verification.ScalarOutputFrame

namespace Noctium.Verification.GenericStateConverseOutputEnvironment
open Backend NativeRelation ScalarNormalization Backend.Native
open GenericStateCircuitParts

/-- Successful scalar source outputs preserve the production seed aliases and
construct the typed output frame used by ordered effects. -/
theorem source_output_environment (state : List StateDecl)
    (entry : Entrypoint) (plan : Impact.Plan) (ctx : EvalContext)
    (hash : Hash) (implementation : HashAgreement ctx hash)
    (values result : EvalEnv) (inputs : Assignment)
    (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × Scalar))
    (frame : OutputFrame)
    (admitted : CanonicalInputs entry.circuit values inputs)
    (circuitAdmission : ScalarCircuitAdmission entry.circuit)
    (accepted : Impact.lower state entry = .ok plan)
    (effects : ∀ effect ∈ entry.effects,
      ScalarGuardedPlanAdmission.ScalarEffect state effect)
    (instrumented : ScalarSourceReadTape.sourceReadInputs ctx entry.effectGuards
      entry.effects.zipIdx (Impact.publicInputReadCount entry.circuit.inputs)
      before = .ok (entries, after))
    (source : entry.circuit.run ctx values = .ok result)
    (outputsAccepted : normalizeOutputs
      (entrypointSeedAliases entry plan) entry.circuit.outputs = .ok frame) :
    TypedEnvironment hash (GenericStateReadAssignment.assign inputs entries)
      frame.1 (result ++ values)
      (GenericStateEffectValidation.initialEffectTypeEnv entry) ∧
      (∀ requirement ∈ frame.2.1,
        ∃ value, interpret hash (GenericStateReadAssignment.assign inputs entries)
          requirement.1 = some value ∧ value.val ≤ requirement.2) ∧
      (∀ assertion ∈ frame.2.2,
        interpret hash (GenericStateReadAssignment.assign inputs entries)
          assertion = some one) := by
  let witness := GenericStateReadAssignment.assign inputs entries
  have canonical :=
    GenericStateConverseInputAdmission.assign_preserves_canonical_inputs
      state entry plan ctx before after entries values inputs admitted
      accepted effects instrumented
  have seed := ScalarEntrypointSeedFrame.entrypointSeedAliases_typedEnvironment
    entry plan hash values witness canonical
  have validation := GenericStateAdmission.lower_circuit_validated
    state entry plan accepted
  obtain ⟨unique, unshadowed⟩ :=
    GenericStateAliases.validated_output_scope Capabilities.crypto entry.circuit validation
  have unused := GenericStateAliases.canonicalInputs_output_unused_of_scope
    entry.circuit values witness canonical unshadowed
  have outputRun :=
    (ScalarNormalization.circuit_run_steps ctx entry.circuit values result source).2
  have expressions : ∀ output ∈ entry.circuit.outputs,
      ScalarExpression output.value := by
    intro output member
    exact (circuitAdmission.outputs output member).choose_spec
  obtain ⟨bounds, assertions, _, _⟩ :=
    GenericStateOutputCompleteness.normalizeOutputs_complete ctx hash
      implementation witness (entrypointSeedAliases entry plan) values
      entry.circuit.outputs expressions frame result seed.aliases unused outputRun
      outputsAccepted
  have valid : ∀ output ∈ entry.circuit.outputs,
      output.value.validate Capabilities.scalarFragment
        (entry.circuit.inputs.map (fun input => (input.name, input.ty))) = .ok () := by
    intro output member
    have crypto := (circuit_validation_parts entry.circuit validation).2 output member
    simpa [Capabilities.scalarFragment] using crypto
  obtain ⟨sameResult, sameRun, _, _, typed⟩ :=
    ScalarOutputFrame.normalizeOutputs_source_frame ctx hash implementation
      witness (entrypointSeedAliases entry plan)
      (entry.circuit.inputs.map (fun input => (input.name, input.ty))) values
      entry.circuit.outputs frame seed unique expressions valid unused unshadowed
      outputsAccepted bounds assertions
  rw [outputRun] at sameRun
  cases sameRun
  exact ⟨by simpa only [GenericStateEffectValidation.initialEffectTypeEnv] using typed,
    bounds, assertions⟩

end Noctium.Verification.GenericStateConverseOutputEnvironment
