import Noctium.Frontend

open scoped Noctium

noctium_witness_circuit typedOctetCast where
  public value : Bytes 3
  let first : UInt 8 := byteAt(value, 0)
  let middle : UInt 8 := byteAt(value, 1)
  let last : UInt 8 := byteAt(value, 2)
  output octets := disclose(vector(first, middle, last))
  output numeric := disclose(tuple(cast(Native, first), cast(UInt 16, middle), last))
  output roundTrip : Bytes 3 := disclose(packBytes(first, middle, last))
end

noctium_contract TypedOctetCast where
  entry inspect uses typedOctetCast where
    return octets
    return numeric
    return bytes : Bytes 3 := roundTrip
  end
end
