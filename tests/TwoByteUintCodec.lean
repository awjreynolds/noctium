import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit encodeTwoByteUint where
  public value : UIntRange 257
  let wire : Bytes 2 := serialize(value, 2)
  output encoded : Bytes 2 := disclose(wire)
  output decoded : UIntRange 257 := disclose(deserialize(UIntRange 257, wire))
end

noctium_circuit decodeTwoByteUint where
  public wire : Bytes 2
  output decoded : UIntRange 257 := disclose(deserialize(UIntRange 257, wire))
end

noctium_contract TwoByteUintCodec where
  entry encode uses encodeTwoByteUint where
    return wire : Bytes 2 := encoded
    return decodedValue : UIntRange 257 := decoded
  end
  entry decode uses decodeTwoByteUint where
    return decodedValue : UIntRange 257 := decoded
  end
end
