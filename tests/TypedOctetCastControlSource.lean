import TypedOctetCast

open Noctium

def main : IO Unit := do
  match Control.compileTypedWithLimits {} typedOctetCast.__program
      "noctium.witness-circuit.typedOctetCast.v1" with
  | .ok plan => IO.println plan.pretty
  | .error diagnostic => throw (IO.userError diagnostic.message)
