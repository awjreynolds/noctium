import Noctium.Verification.ScalarTranslation

/-!
States in full what the two scalar lowering theorems prove, and lists their axioms. A theorem that
proves less, or another statement, does not compile here.

Limit: the definitions that the statements use, such as `CircuitSatisfies`, are not pinned. A
change to one of them can change what the theorems mean and still compile.
`scripts/proofs/replay-scalar-roles.py` replays the proofs in a fresh kernel.
-/

namespace ScalarCircuitRoleTests
open Lean Noctium Noctium.Backend Noctium.Verification
open Noctium.Verification.NativeRelation
open ScalarNormalization (CanonicalInputs ScalarCircuitAdmission valueNumber)
open ScalarWitnessConstruction (InputFrame)

/-- Soundness: a satisfying assignment gives a successful source run with the same outputs. -/
abbrev Soundness : Prop :=
  ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
  ∀ (circuit : Circuit) (values : EvalEnv) (json : Json) (relation : Program)
    (streams : InputStreams) (witness : Assignment) (publicGroups : List (List Scalar)),
  CanonicalInputs circuit values witness →
  ScalarCircuitAdmission circuit →
  Zkir.lowerCircuit circuit = .ok json →
  NativeRelationJson.decode json = .ok relation →
  CircuitSatisfies hash relation streams witness publicGroups →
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
      (witness ("%input_" ++ input.name)).val ≤ Native.sourceMaximum input.ty)

/-- Completeness: a successful source run has a satisfying witness with the same outputs. -/
abbrev Completeness : Prop :=
  ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
  ∀ (circuit : Circuit) (values result : EvalEnv) (inputs : Assignment) (json : Json)
    (relation : Program),
  CanonicalInputs circuit values inputs →
  ScalarCircuitAdmission circuit →
  Zkir.lowerCircuit circuit = .ok json →
  NativeRelationJson.decode json = .ok relation →
  circuit.run ctx values = .ok result →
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
      (result.map (fun pair => scalar (valueNumber pair.2)))

example : Soundness := @ScalarTranslationSoundness.lowerCircuit_sound
example : Completeness := @ScalarWitnessConstruction.lowerCircuit_complete

/-- info: 'Noctium.Verification.ScalarTranslationSoundness.lowerCircuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ScalarTranslationSoundness.lowerCircuit_sound

/-- info: 'Noctium.Verification.ScalarWitnessConstruction.lowerCircuit_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ScalarWitnessConstruction.lowerCircuit_complete

end ScalarCircuitRoleTests
