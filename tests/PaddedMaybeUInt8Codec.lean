import Noctium.Authoring
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium
open Noctium.Helpers

namespace PaddedMaybeUInt8Codec

private def uint8Wire : Wire.Codec := {
  payload := .scalar (.uint 255)
  frameBytes := 1
}

private def maybeWire : Wire.Codec := {
  Wire.maybe "PaddedMaybeUInt8Codec.MaybeUInt8" uint8Wire with
  frameBytes := 3
}

noctium_witness_circuit encodeMaybe using maybeWire where
  private value : Payload maybeWire
  output encoded : Bytes 5 := disclose(serialize(encode(maybeWire, value), 5))
end

noctium_witness_circuit decodeMaybe using maybeWire where
  private frame : Bytes 5
  output decoded := disclose(decode(maybeWire, deserialize(Bytes 3, frame)))
end

noctium_witness_circuit transcode using maybeWire where
  private frame : Bytes 5
  output encoded : Bytes 5 :=
    disclose(serialize(encode(maybeWire, decode(maybeWire, deserialize(Bytes 3, frame))), 5))
end

noctium_contract Codec where
  entry encodeMaybe uses encodeMaybe where
    return encoding : Bytes 5 := encoded
  end
  entry decodeMaybe uses decodeMaybe where
    return decoded
  end
  entry transcode uses transcode where
    return encoding : Bytes 5 := encoded
  end
end

#guard Codec.entrypoints.all fun entrypoint =>
  match Backend.Zkir.lowerEntrypoint Codec.state entrypoint with
  | .ok _ => Bool.true
  | .error _ => Bool.false

end PaddedMaybeUInt8Codec
