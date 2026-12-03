import Noctium.Frontend

open scoped Noctium
open Noctium

private def narrowTupleWire : Helpers.Wire.Codec := {
  payload := .tuple [.scalar (.uint 7), .scalar (.uint 15), .scalar (.uint 1)]
  frameBytes := 3
}

noctium_witness_circuit narrowBytePacking using narrowTupleWire where
  public values : Payload narrowTupleWire
  output packed : Bytes 3 := disclose(packBytes(..values))
end

noctium_contract NarrowBytePacking where
  entry inspect uses narrowBytePacking where
    return result : Bytes 3 := packed
  end
end
