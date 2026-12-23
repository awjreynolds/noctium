import Noctium.Verification.ScalarCircuitWitness
import Noctium.Verification.ShippedRewrites

/-! Source correspondence for the standalone artifact an ordinary build ships.
Both directions use the relation built with rewrites off, whose acceptance is
a fact about the circuit alone. -/

namespace Noctium.Verification.ShippedCircuit

open Lean Backend NativeRelation NativeRelationJson ScalarNormalization ShippedRewrites
open ScalarWitnessConstruction (InputFrame)

/-- A satisfying assignment for the shipped standalone relation executes the
original circuit, with its returns, ordered public groups, input streams and
input bounds. -/
theorem shipped_circuit_run_sound (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) (circuit : Circuit) (values : EvalEnv)
    (baseline shipped : Json) (baselineRelation relation : Program) (streams : InputStreams)
    (witness : NativeRelation.Assignment) (publicGroups : List (List Scalar))
    (admitted : CanonicalInputs circuit values witness)
    (scalarAdmission : ScalarCircuitAdmission circuit)
    (rewritesOff : Zkir.lowerCircuit circuit = .ok baseline)
    (baselineDecoded : decode baseline = .ok baselineRelation)
    (lowered : Zkir.lowerCircuit circuit defaultRewrites = .ok shipped)
    (decoded : decode shipped = .ok relation)
    (satisfies : CircuitSatisfies hash relation streams witness publicGroups) :
    ∃ result, circuit.run ctx values = .ok result ∧
      result.map Prod.fst = circuit.outputs.map (·.name) ∧
      relation.returns witness = result.map (fun pair => scalar (valueNumber pair.2)) ∧
      streams.publicValues = (circuit.inputs.filter (·.visibility == .«public»)).map
        (fun input => witness ("%input_" ++ input.name)) ∧
      streams.privateValues = (circuit.inputs.filter (·.visibility == .private)).map
        (fun input => witness ("%input_" ++ input.name)) ∧
      publicGroups = (circuit.inputs.filter (·.visibility == .«public»)).map
        (fun input => [witness ("%input_" ++ input.name)]) ++
          (if result.isEmpty then [] else
            [result.map (fun pair => scalar (valueNumber pair.2))]) ∧
      (result ≠ [] → relation.returns witness = publicGroups.getLastD []) ∧
      (∀ input ∈ circuit.inputs,
        (witness ("%input_" ++ input.name)).val ≤ Native.sourceMaximum input.ty) := by
  have original := (shipped_circuit_relation_iff rewritesOff lowered baselineDecoded decoded
    _ _ _ _ _).mpr satisfies.withObservedReturns
  rw [← original.outputs]
  exact ScalarTranslationSoundness.lowerCircuit_sound ctx hash implementation circuit values
    baseline baselineRelation streams witness publicGroups admitted scalarAdmission rewritesOff
    baselineDecoded original.circuit

/-- A successful source run has a satisfying assignment for the shipped
standalone relation, with the exact source streams, groups and returns. -/
theorem shipped_circuit_run_complete (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) (circuit : Circuit) (values result : EvalEnv)
    (inputs : NativeRelation.Assignment)
    (baseline shipped : Json) (baselineRelation relation : Program)
    (admitted : CanonicalInputs circuit values inputs)
    (scalarAdmission : ScalarCircuitAdmission circuit)
    (rewritesOff : Zkir.lowerCircuit circuit = .ok baseline)
    (baselineDecoded : decode baseline = .ok baselineRelation)
    (lowered : Zkir.lowerCircuit circuit defaultRewrites = .ok shipped)
    (decoded : decode shipped = .ok relation)
    (success : circuit.run ctx values = .ok result) :
    ∃ witness, InputFrame inputs witness ∧
      Satisfies hash relation
        {publicValues := (circuit.inputs.filter (·.visibility == .«public»)).map
          (fun input => inputs ("%input_" ++ input.name)),
         privateValues := (circuit.inputs.filter (·.visibility == .private)).map
          (fun input => inputs ("%input_" ++ input.name))}
        witness
        ((circuit.inputs.filter (·.visibility == .«public»)).map
          (fun input => [inputs ("%input_" ++ input.name)]) ++
          (if result.isEmpty then [] else [result.map (fun pair => scalar (valueNumber pair.2))]))
        (result.map (fun pair => scalar (valueNumber pair.2))) := by
  obtain ⟨witness, frame, satisfies⟩ := ScalarWitnessConstruction.lowerCircuit_complete ctx hash
    implementation circuit values result inputs baseline baselineRelation admitted scalarAdmission
    rewritesOff baselineDecoded success
  exact ⟨witness, frame, (shipped_circuit_relation_iff rewritesOff lowered baselineDecoded decoded
    _ _ _ _ _).mp satisfies⟩

end Noctium.Verification.ShippedCircuit
