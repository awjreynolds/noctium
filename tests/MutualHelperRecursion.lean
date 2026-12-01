import Noctium.Frontend
open Noctium.Helpers

def mutualHelperProgram : Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "first", parameters := [⟨"value", .native⟩]
     result := .scalar .native
     body := [.return (some (.call "second" [.ref "value"]))]},
    {id := ⟨0, 1⟩, name := "second", parameters := [⟨"value", .native⟩]
     result := .scalar .native
     body := [.return (some (.binary .add (.ref "value") (.native 1)))]}]
  exports := [{name := "run", target := ⟨0, 0⟩, inputs := [
    {name := "value", ty := .native, visibility := .public}]}]
}

open scoped Noctium
noctium_helper_circuit mutualHelperCircuit from mutualHelperProgram entry "run"

noctium_contract MutualHelperRecursion where
  entry run uses mutualHelperCircuit where
    return answer : Native := result
  end
end

private def helperContext : Noctium.EvalContext := {
  modulus := Noctium.Field.modulus
  poseidon2 := fun _ _ _ => .error "hash unavailable"
}

#guard match Noctium.Helpers.compile mutualHelperProgram "run" with
  | .ok circuit =>
    match circuit.run helperContext [("value", .native 2)] with
    | .ok values => values.lookup "result" == some (.native 3)
    | .error _ => Bool.false
  | .error _ => Bool.false
