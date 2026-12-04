import WitnessVisibility

open Noctium

def main : IO Unit := do
  let program := WitnessVisibility.revealSelected.__program
  match Control.compileTypedWithLimits {} program
      "noctium.witness-circuit.WitnessVisibility.revealSelected.v1" with
  | .ok plan => IO.println plan.pretty
  | .error diagnostic => throw (IO.userError diagnostic.message)
