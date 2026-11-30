import CompositeEitherInput

open Noctium

def main : IO Unit := do
  let program := CompositeEitherInput.echoNested.__program
  match Control.compileTypedWithLimits {} program
      "noctium.witness-circuit.CompositeEitherInput.echoNested.v1" with
  | .ok plan => IO.println plan.pretty
  | .error diagnostic => throw (IO.userError diagnostic.message)
