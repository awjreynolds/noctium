import ReadableNominalScalarSerialization

open Noctium

def main : IO Unit := do
  match Control.compileTypedWithLimits {}
      ReadableNominalScalarSerialization.transcode.__program
      "noctium.witness-circuit.ReadableNominalScalarSerialization.transcode.v1" with
  | .ok plan => IO.println plan.pretty
  | .error diagnostic => throw (IO.userError diagnostic.message)
