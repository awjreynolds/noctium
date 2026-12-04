import FramedRecordVectorCodec

open Noctium

def main : IO Unit := do
  let program := FramedRecordVectorCodec.decodeReadings.__program
  match Control.compileTypedWithLimits {} program
      "noctium.witness-circuit.FramedRecordVectorCodec.decodeReadings.v1" with
  | .ok plan => IO.println plan.pretty
  | .error diagnostic => throw (IO.userError diagnostic.message)
