import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers
open Noctium.Types

namespace UnknownRecordField

private def readingWire : Helpers.Wire.Codec := {
  payload := .structure "UnknownRecordField.Reading"
  frameBytes := 34
  composites := {structures := [{
    id := "UnknownRecordField.Reading"
    fields := [
      {name := "a", type := .scalar (.uint 255)},
      {name := "b", type := .scalar .bool},
      {name := "c", type := .scalar .native}
    ]
  }]}
}

noctium_witness_circuit inspect using readingWire where
  public seed : Native


  let reading := record(Payload readingWire, {
    a := uint(13),
    b := true,
    c := add(seed, 3)
  })
  output result := disclose(reading)
end

end UnknownRecordField

noctium_contract UnknownRecordField where
  entry inspect uses UnknownRecordField.inspect where
    return result
  end
end
