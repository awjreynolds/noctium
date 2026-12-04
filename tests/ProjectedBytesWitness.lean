import Noctium.Frontend

open scoped Noctium
open Noctium

namespace ProjectedBytesWitness

noctium_witness fetchPacket(amount : UInt 8, secret : Bytes 4) : Bytes 4

noctium_witness_circuit releaseEdges where
  public amount : UInt 8
  private secret : Bytes 4
  let returned := witness fetchPacket(amount, secret)
  let first : UInt 8 := disclose(byteAt(returned, 0))
  let last : UInt 8 := disclose(byteAt(returned, 3))
  output released : Bytes 2 := concatBytes(serialize(first, 1), serialize(last, 1))
end

end ProjectedBytesWitness

noctium_contract ProjectedBytesWitness where
  entry releaseEdges uses ProjectedBytesWitness.releaseEdges where
    return releasedResult : Bytes 2 := released
  end
end
