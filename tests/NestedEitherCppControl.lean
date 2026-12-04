import NestedEitherReturn

open Noctium

def main : IO Unit := do
  let program := NestedEitherReturn.choose.__program
  match Control.compileTypedWithLimits {} program
      "noctium.witness-circuit.NestedEitherReturn.choose.v1" with
  | .ok plan => IO.println plan.pretty
  | .error diagnostic => throw (IO.userError diagnostic.message)
