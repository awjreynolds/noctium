import Noctium.Semantics

open Noctium

private def nativeRef (name : String) : Expr .native := .ref name

private def rawPermutationCircuit : Circuit := {
  name := "rawPoseidonSourceEval"
  inputs := [
    {name := "a", ty := .native, visibility := .«public»},
    {name := "b", ty := .native, visibility := .«public»},
    {name := "c", ty := .native, visibility := .«public»}]
  outputs := [
    {name := "lane0", ty := .native,
      value := .poseidonPermutationLane ⟨0, by decide⟩
        (nativeRef "a") (nativeRef "b") (nativeRef "c")},
    {name := "lane1", ty := .native,
      value := .poseidonPermutationLane ⟨1, by decide⟩
        (nativeRef "a") (nativeRef "b") (nativeRef "c")},
    {name := "lane2", ty := .native,
      value := .poseidonPermutationLane ⟨2, by decide⟩
        (nativeRef "a") (nativeRef "b") (nativeRef "c")}]
}

private def permutationOracle (a b c : Nat) : Except String (Array Nat) :=
  .ok #[
    (a + 3 * b + 5 * c + 11) % Field.modulus,
    (7 * a + 11 * b + 13 * c + 17) % Field.modulus,
    (19 * a + 23 * b + 29 * c + 31) % Field.modulus]

private def legacyContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused Poseidon2 oracle"
  poseidonPermutationV1 := permutationOracle
}

private def continuationContext : EvalContext := {
  legacyContext with
  enablePoseidonPermutationV1 := true
}

private def sourceInputs : EvalEnv := [
  ("a", .native 2), ("b", .native 3), ("c", .native 5)]

private def expectedOutputs : EvalEnv := [
  ("lane0", .native ((2 + 3 * 3 + 5 * 5 + 11) % Field.modulus)),
  ("lane1", .native ((7 * 2 + 11 * 3 + 13 * 5 + 17) % Field.modulus)),
  ("lane2", .native ((19 * 2 + 23 * 3 + 29 * 5 + 31) % Field.modulus))]

private def outputMatches (result : Except String EvalEnv) : Bool :=
  match result with
  | .ok outputs => outputs == expectedOutputs
  | .error _ => false

private def errorMatches (result : Except String EvalEnv) (message : String) : Bool :=
  match result with
  | .ok _ => false
  | .error actual => actual == message

-- An older/default context rejects the opcode at circuit admission even when
-- a raw host oracle has been supplied.
#guard legacyContext.enablePoseidonPermutationV1 == false
#guard !(evaluationCapabilities legacyContext).poseidonPermutationV1
#guard errorMatches (Circuit.run legacyContext rawPermutationCircuit sourceInputs)
  "target lacks qualified raw Poseidon permutation support"

-- The explicit local-continuation opt-in evaluates all three projections from
-- one width-three oracle result.
#guard continuationContext.enablePoseidonPermutationV1 == true
#guard (evaluationCapabilities continuationContext).poseidonPermutationV1
#guard outputMatches (Circuit.run continuationContext rawPermutationCircuit sourceInputs)

-- Enabling validation without providing the target oracle still fails closed.
private def unavailableOracleContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused Poseidon2 oracle"
  enablePoseidonPermutationV1 := true
}

#guard errorMatches
  (Circuit.run unavailableOracleContext rawPermutationCircuit sourceInputs)
  "raw Poseidon permutation oracle is unavailable"

private def malformedOracleContext : EvalContext := {
  continuationContext with
  poseidonPermutationV1 := fun _ _ _ => .ok #[1, 2]
}

#guard errorMatches
  (Circuit.run malformedOracleContext rawPermutationCircuit sourceInputs)
  "raw Poseidon permutation oracle returned a malformed lane vector"

private def noncanonicalOracleContext : EvalContext := {
  continuationContext with
  poseidonPermutationV1 := fun _ _ _ => .ok #[1, 2, Field.modulus]
}

#guard errorMatches
  (Circuit.run noncanonicalOracleContext rawPermutationCircuit sourceInputs)
  "raw Poseidon permutation oracle returned a malformed lane vector"

private def noncanonicalInput : EvalEnv := [
  ("a", .native Field.modulus), ("b", .native 3), ("c", .native 5)]

#guard errorMatches
  (Circuit.run continuationContext rawPermutationCircuit noncanonicalInput)
  "noncanonical input 'a'"
