import Noctium.Verification.ScalarTranslation

namespace ScalarTranslationTests
open Lean Noctium Noctium.Backend Noctium.Verification
open NativeRelation ScalarNormalization
open ScalarTranslationSoundness (defaultLoweredRows)
open ScalarValidationOpcodeProfile (checkedScalarOpcodeProfile)
open ScalarTranslation (lowerCircuit_complete lowerCircuit_satisfiable_iff)

private def ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .ok 0}
private def hash : Hash := fun _ => zero
private theorem implementation : HashAgreement ctx hash := by
  constructor
  · rfl
  · intro domain left right
    rfl

private def discardedUnderflow : Circuit := {
  name := "discardedUnderflow"
  outputs := [{name := "result", ty := .native, value := .letE "ignored" (.usub (.uint 7 1) (.uint 7 2)) (.native 9)}]
}

private def nested : Circuit := {
  name := "nested"
  outputs := [{
    name := "result"
    ty := .native
    value := .letE "x" (.native 2)
      (.letE "y" (.add (.ref "x") (.native 3)) (.mul (.ref "y") (.ref "y"))) }]
}

private def shadowed : Circuit := {
  name := "shadowed"
  outputs := [{
    name := "result"
    ty := .native
    value := .letE "x" (.native 2)
      (.letE "x" (.add (.ref "x") (.native 3)) (.mul (.ref "x") (.ref "x"))) }]
}

private def checkedLowering (circuit : Circuit) : Bool :=
  match Zkir.lowerCircuit circuit with
  | .error _ => false
  | .ok json =>
    match NativeRelationJson.decode json with
    | .error _ => false
    | .ok program => checkedScalarOpcodeProfile (defaultLoweredRows circuit).toList.zipIdx program.instructions

#guard checkedLowering discardedUnderflow
#guard checkedLowering nested
#guard match Zkir.lowerCircuit shadowed with
  | .error diagnostic => diagnostic.message == "binder 'x' is already in scope"
  | .ok _ => false

private theorem discardedUnderflowRun :
    discardedUnderflow.run ctx [] = .error "unsigned subtraction underflow" := by cbv
private theorem nestedRun :
    nested.run ctx [] = .ok [("result", .native 25)] := by cbv

private theorem emptyInputs (circuit : Circuit) (empty : circuit.inputs = []) (witness : Assignment) :
    CanonicalInputs circuit [] witness := by
  constructor
  · rfl
  · simp
  · simp [empty]
  · simp [empty]

private theorem discardedUnderflowAdmission : ScalarCircuitAdmission discardedUnderflow := by
  constructor
  · simp [discardedUnderflow]
  · intro returned member
    simp only [discardedUnderflow, List.mem_singleton] at member
    subst returned
    exact ⟨.native, .letE _ _ _ (.uint 7) (.usub _ _ (.uint 7 1) (.uint 7 2)) (.native 9)⟩

private theorem nestedAdmission : ScalarCircuitAdmission nested := by
  constructor
  · simp [nested]
  · intro returned member
    simp only [nested, List.mem_singleton] at member
    subst returned
    exact ⟨.native, .letE _ _ _ .native (.native 2)
      (.letE _ _ _ .native (.add _ _ (.ref "x" .native) (.native 3))
        (.mul _ _ (.ref "y" .native) (.ref "y" .native)))⟩

/-- Every satisfying assignment would force successful source execution. An
unused partial expression therefore has no satisfying native assignment. -/
example (json : Json) (program : Program) (streams : InputStreams) (witness : Assignment)
    (groups : List (List Scalar))
    (lowered : Zkir.lowerCircuit discardedUnderflow = .ok json)
    (decoded : NativeRelationJson.decode json = .ok program)
    (satisfies : CircuitSatisfies hash program streams witness groups) : False := by
  have nativeWitness : ∃ assignment, ScalarWitnessConstruction.InputFrame witness assignment ∧
      ∀ instruction ∈ program.instructions, instruction.Holds hash assignment :=
    ⟨witness, fun _ => rfl, satisfies.instructions⟩
  obtain ⟨result, successful⟩ := (lowerCircuit_satisfiable_iff ctx hash implementation
    discardedUnderflow [] witness json program (emptyInputs discardedUnderflow rfl witness)
    discardedUnderflowAdmission lowered decoded).mpr nativeWitness
  rw [discardedUnderflowRun] at successful
  cases successful

/-- Completeness supplies a witness for the actual emitted CSE program with nested lets,
with an authenticated final Impact vector and exact host returns. -/
example (json : Json) (program : Program)
    (lowered : Zkir.lowerCircuit nested = .ok json)
    (decoded : NativeRelationJson.decode json = .ok program) :
    ∃ witness, Satisfies hash program {publicValues := [], privateValues := []}
      witness [[scalar 25]] [scalar 25] := by
  obtain ⟨witness, frame, satisfies⟩ := lowerCircuit_complete ctx hash implementation nested []
    [("result", .native 25)] (fun _ => zero) json program
    (emptyInputs nested rfl _) nestedAdmission lowered decoded nestedRun
  exact ⟨witness, by simpa [nested, valueNumber] using satisfies⟩

end ScalarTranslationTests
