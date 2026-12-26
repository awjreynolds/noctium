import Noctium.Frontend

open scoped Noctium

namespace ScalarSerialization

noctium_circuit transcode where
  private flagFrame : Bytes 5
  private countFrame : Bytes 5
  private fieldFrame : Bytes 36
  private scalarFrame : Bytes 34
  private byteFrame : Bytes 5
  let flag : Bool := deserialize(Bool, flagFrame)
  let count : UIntRange 301 := deserialize(UIntRange 301, countFrame)
  let field : Native := deserialize(Native, fieldFrame)
  let scalar : Secp256k1Scalar := deserialize(Secp256k1Scalar, scalarFrame)
  output flagWire : Bytes 5 := disclose(serialize(flag, 5))
  output countWire : Bytes 6 := disclose(serialize(count, 6))
  output fieldWire : Bytes 36 := disclose(serialize(field, 36))
  output scalarWire : Bytes 34 := disclose(serialize(scalar, 34))
  output bytesWire : Bytes 7 := disclose(serialize(deserialize(Bytes 2, byteFrame), 7))
end

noctium_contract Codec where
  entry transcode uses transcode where
    return flagEncoding : Bytes 5 := flagWire
    return countEncoding : Bytes 6 := countWire
    return fieldEncoding : Bytes 36 := fieldWire
    return scalarEncoding : Bytes 34 := scalarWire
    return bytesEncoding : Bytes 7 := bytesWire
  end
end

end ScalarSerialization
