import Noctium.Authoring
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium
open Noctium.Helpers

namespace FramedRecordVectorCodec

private def readingsWire : Wire.Codec := {
  payload := .vector 2 (.structure "FramedRecordVectorCodec.Reading")
  frameBytes := 7
  composites := {structures := [{
    id := "FramedRecordVectorCodec.Reading"
    fields := [
      {name := "active", type := .scalar .bool},
      {name := "count", type := .scalar (.uint 65535)}
    ]
  }]}
}

noctium_witness_circuit encodeReadings using readingsWire where
  private readings : Payload readingsWire
  output encoded : Bytes 7 := disclose(encode(readingsWire, readings))
end

noctium_witness_circuit transcode using readingsWire where
  private frame : Bytes 7
  output encoded : Bytes 7 := disclose(encode(readingsWire, decode(readingsWire, frame)))
end

noctium_witness_circuit decodeReadings using readingsWire where
  private frame : Bytes 7
  output readings := disclose(decode(readingsWire, frame))
end

noctium_contract Codec where
  entry encodeReadings uses encodeReadings where
    return encoding : Bytes 7 := encoded
  end
  entry transcode uses transcode where
    return encoding : Bytes 7 := encoded
  end
  entry decodeReadings uses decodeReadings where
    return readings
  end
end

#guard Codec.entrypoints.all fun entrypoint =>
  match Backend.Zkir.lowerEntrypoint Codec.state entrypoint with
  | .ok _ => Bool.true
  | .error _ => Bool.false

end FramedRecordVectorCodec
