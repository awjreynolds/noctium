import InactiveEitherMaybeTransientHash

open Noctium

def main : IO Unit := do
  match Control.compileTypedWithLimits {}
      InactiveEitherMaybeTransientHash.hashInactiveValue.__program
      "noctium.witness-circuit.InactiveEitherMaybeTransientHash.hashInactiveValue.v1" with
  | .ok plan => IO.println plan.pretty
  | .error diagnostic => throw (IO.userError diagnostic.message)
