import PrivateStateMixed

open Noctium

def main : IO Unit := do
  match Control.compileTypedWithLimits {} PrivateStateMixed.consumeConditional.__program
      "noctium.witness-circuit.PrivateStateMixed.consumeConditional.v1" with
  | .ok plan => IO.println plan.pretty
  | .error diagnostic => throw (IO.userError diagnostic.message)
