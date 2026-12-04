import EndVectorSlice

open Noctium

def main : IO Unit := do
  match Control.compileTypedWithLimits {} EndVectorSlice.terminal.__program
      "noctium.witness-circuit.EndVectorSlice.terminal.v1" with
  | .ok plan => IO.println plan.pretty
  | .error diagnostic => throw (IO.userError diagnostic.message)
