import Noctium.Verification.GenericStateAdmissionBridge
import Noctium.Verification.GenericStateEffectValidation
import Noctium.Verification.GenericStateAliases
import Noctium.Verification.GenericStateCaps
import Noctium.Backend.NativeExpected
import Noctium.Verification.ScalarNormalizationSoundness

namespace Noctium.Verification.GenericStateAdmission
open Backend

/-- Production lowering accepts only plans checked by the production validator. -/
theorem lower_validated (state : List StateDecl) (ep : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state ep = .ok plan) :
    plan.validate ep = .ok () :=
  Impact.lower_validated state ep plan accepted

/-- Production lowering ran the actual source-effect capability set. -/
theorem lower_source_validated (state : List StateDecl) (ep : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state ep = .ok plan) :
    ep.validate GenericStateEffectValidation.stateEffectCaps state = .ok () :=
  GenericStateEffectValidation.lower_source_validated state ep plan accepted

/-- The production source validator checked the circuit under the full crypto
capabilities, rather than the older Poseidon-only subset. -/
theorem lower_circuit_validated (state : List StateDecl) (ep : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state ep = .ok plan) :
    ep.circuit.validate Capabilities.crypto = .ok () := by
  have checked :=
    GenericStateEffectValidation.lower_circuit_validated_source state ep plan accepted
  simpa only [GenericStateCaps.circuit_validate_source_crypto] using checked

theorem lower_output_names_unused (state : List StateDecl) (ep : Entrypoint)
    (plan : Impact.Plan) (values : EvalEnv)
    (inputs : NativeRelation.Assignment)
    (admitted : ScalarNormalization.CanonicalInputs ep.circuit values inputs)
    (accepted : Impact.lower state ep = .ok plan) :
    ∀ output ∈ ep.circuit.outputs, values.lookup output.name = none := by
  exact GenericStateAliases.canonicalInputs_output_unused_of_scope
    ep.circuit values inputs admitted
    (GenericStateAliases.validated_output_scope Capabilities.crypto ep.circuit
      (lower_circuit_validated state ep plan accepted)).2

/-- The accepted plan retains its fallible public-input prefix and the exact
guarded effect trace. -/
theorem lower_guarded_trace (state : List StateDecl) (ep : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state ep = .ok plan) :
    ∃ boundaries inputPlan,
      Impact.lowerWithEffectBoundaries state ep = .ok (plan, boundaries) ∧
      Impact.publicInputPlan ep.circuit.inputs
        {pagedBindings := ep.pagedBindings} = .ok inputPlan ∧
      Impact.GuardedEffectTrace state ep.effectGuards ep.effects.zipIdx
        inputPlan plan boundaries :=
  GenericStateAdmissionPrefix.lower_guarded_effect_trace state ep plan accepted

/-- Accepted native field literals and opcode constants remain admissible. -/
theorem lower_operations_admitted (state : List StateDecl) (ep : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state ep = .ok plan) :
    ∀ operation ∈ plan.operations,
      GenericStateOps.FieldAdmitted operation :=
  GenericStateAdmissionBridge.lower_field_admission state ep plan accepted

/-- The expected constructor preserves every per-operation field group in
order. A single operation is allowed to contribute several VM groups. -/
theorem expected_operation_groups (span : SourceSpan)
    (aliases : Native.AliasEnvironment) (operations : List Impact.Op)
    (initialBounds : List (Native.Term × Nat))
    (groups : List (List Native.Term)) (bounds : List (Native.Term × Nat))
    (assertions : List Native.Term)
    (accepted : Native.collectOperations span aliases operations initialBounds =
      .ok (groups, bounds, assertions)) :
    ∃ pieces,
      operations.mapM (Native.collectOperation span aliases) = .ok pieces ∧
      groups = pieces.flatMap (fun piece => piece.1) ∧
      bounds = initialBounds ++ pieces.flatMap (fun piece => piece.2.1) ∧
      assertions = pieces.flatMap (fun piece => piece.2.2) := by
  unfold Native.collectOperations at accepted
  cases collected : operations.mapM (Native.collectOperation span aliases) with
  | error message =>
    simp [collected, Except.map, Functor.map] at accepted
  | ok pieces =>
    simp [collected, Except.map] at accepted
    cases accepted
    exact ⟨pieces, rfl, rfl, rfl, rfl⟩

def planTypes (plan : Impact.Plan) (ep : Entrypoint) : TypeEnv :=
  ep.circuit.inputs.map (fun input => (input.name, input.ty)) ++
  ep.circuit.outputs.map (fun output => (output.name, output.ty)) ++
  (plan.reads.drop ((ep.circuit.inputs.filter
    (·.visibility == .«public»)).length)).map
      (fun read => (read.name, read.ty))

end Noctium.Verification.GenericStateAdmission
