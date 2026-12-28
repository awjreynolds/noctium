import Noctium.Compile.Witness
import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers

namespace InactiveEitherMaybeTransientHash

private def boolWire : Helpers.Wire.Codec := {
  payload := .scalar .bool
  frameBytes := 1
}

private def uint8Wire : Helpers.Wire.Codec := {
  payload := .scalar (.uint 255)
  frameBytes := 1
}

private def maybeWire : Helpers.Wire.Codec := Helpers.Wire.maybe
  "InactiveEitherMaybeTransientHash.MaybeUInt8" uint8Wire

private def valueWire : Helpers.Wire.Codec := Helpers.Wire.either
  "InactiveEitherMaybeTransientHash.BoolOrMaybeUInt8" boolWire maybeWire

#guard valueWire.frameBytes == 4

noctium_witness_circuit hashInactiveValue using valueWire where
  private value : Payload valueWire
  output valueDigest : Native := disclose(transientHashValue(value))
end

/-- undisclosed private parameter 'value.is_left' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsImplicitHashRelease using valueWire where
  private value : Payload valueWire
  output digest : Native := transientHashValue(value)
end

#guard (Noctium.Witness.compile hashInactiveValue.__program
  "noctium.witness-circuit.InactiveEitherMaybeTransientHash.hashInactiveValue.v1").isOk

end InactiveEitherMaybeTransientHash

noctium_contract InactiveEitherMaybeTransientHash where
  entry digest uses InactiveEitherMaybeTransientHash.hashInactiveValue where
    return digest : Native := valueDigest
  end
end
