import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers
open Noctium.Types

namespace PartiallyPositionalRecord

private def readingWire : Helpers.Wire.Codec := {
  payload := .structure "PartiallyPositionalRecord.Reading"
  frameBytes := 34
  composites := {structures := [{
    id := "PartiallyPositionalRecord.Reading"
    fields := [
      {name := "a", type := .scalar (.uint 255)},
      {name := "b", type := .scalar .bool},
      {name := "c", type := .scalar .native}
    ]
  }]}
}

noctium_witness observeA(marker : Native) : UInt 8
noctium_witness observeB(marker : Native) : Bool
noctium_witness observeC(marker : Native) : Native

noctium_witness_circuit inspect using readingWire where
  public seed : Native
  let reading := record(Payload readingWire, {
    c := witness observeC(add(seed, 3)),
    b := witness observeB(add(seed, 2)),
    a := witness observeA(add(seed, 1))
  })
  output result := disclose(reading)
end

#guard (Noctium.Witness.compile inspect.__program
  "noctium.witness-circuit.PartiallyPositionalRecord.inspect.v1").isOk

/- error: duplicate record field 'a' -/
#guard_msgs (substring := true) in
noctium_witness_circuit duplicateA using readingWire where
  public seed : Native
  output result := disclose(record(Payload readingWire, {
    a := uint(13), a := uint(14), b := true, c := 17
  }))
end

end PartiallyPositionalRecord

noctium_contract PartiallyPositionalRecord where
  entry inspect uses PartiallyPositionalRecord.inspect where
    return result
  end
end
