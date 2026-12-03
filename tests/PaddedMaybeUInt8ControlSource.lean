import PaddedMaybeUInt8Codec

open Noctium

def main : IO Unit := do
  match Control.compileTypedWithLimits {}
      PaddedMaybeUInt8Codec.decodeMaybe.__program
      "noctium.witness-circuit.PaddedMaybeUInt8Codec.decodeMaybe.v1" with
  | .ok plan => IO.println plan.pretty
  | .error diagnostic => throw (IO.userError diagnostic.message)
