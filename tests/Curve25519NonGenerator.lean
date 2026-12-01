import Noctium.Frontend

open scoped Noctium

noctium_circuit nonGeneratorInputs where
  public point : Curve25519Point
  public scalar : Curve25519Scalar
end

noctium_contract Curve25519NonGenerator where
  entry project uses nonGeneratorInputs where
    return x : Curve25519Base := disclose(curveX(point))
    return y : Curve25519Base := disclose(curveY(point))
    return compressed : Bytes 32 := disclose(foreignToBytes(point))
    return transportedScalar : Curve25519Scalar := disclose(scalar)
  end
end
