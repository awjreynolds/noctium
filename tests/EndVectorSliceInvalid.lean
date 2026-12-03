import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers
open Noctium.Types

private def payloadWire : Helpers.Wire.Codec := {
  payload := .vector 2 (.scalar (.uint 255))
  frameBytes := 2
}

noctium_witness_circuit invalidEndVectorSlice using payloadWire where
  public payload : Payload payloadWire
  output result := disclose(slice(payload, 3, 3))
end
