import Noctium.Frontend

open scoped Noctium

noctium_circuit curve25519Reduce64 where
  private raw : Bytes 64
  output reducedBytes : Bytes 32 := disclose(foreignToBytes(foreignFromBytes(Curve25519Scalar, raw)))
end

noctium_contract Curve25519Reduce64 where
  entry reduce uses curve25519Reduce64 where
    return reduced : Bytes 32 := reducedBytes
  end
end
