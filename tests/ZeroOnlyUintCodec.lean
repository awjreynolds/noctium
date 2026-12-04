import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit zeroOnlyUintCodec where
  public value : UIntRange 1
  let exact : Bytes 0 := serialize(value, 0)
  let padded : Bytes 2 := serialize(value, 2)
  output exactWire : Bytes 0 := disclose(exact)
  output exactValue : UIntRange 1 := disclose(deserialize(UIntRange 1, exact))
  output paddedWire : Bytes 2 := disclose(padded)
  output paddedValue : UIntRange 1 := disclose(deserialize(UIntRange 1, padded))
end

noctium_circuit zeroOnlyPaddedDecode where
  public frame : Bytes 2
  output decoded : UIntRange 1 := disclose(deserialize(UIntRange 1, frame))
end

noctium_contract ZeroOnlyUintCodec where
  entry inspect uses zeroOnlyUintCodec where
    return exactResult : Bytes 0 := exactWire
    return decodedResult : UIntRange 1 := exactValue
    return paddedResult : Bytes 2 := paddedWire
    return paddedDecodedResult : UIntRange 1 := paddedValue
  end
  entry decodePadded uses zeroOnlyPaddedDecode where
    return result : UIntRange 1 := decoded
  end
end
