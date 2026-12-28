import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit historicCapacityWriteInputs where
  private position : UInt 64
  private leafHash : Bytes32
end

noctium_circuit historicCapacityRootInputs where
  private expectedRoot : Native
end

noctium_circuit historicCapacityNoInputs where
end

noctium_contract NativeHistoricMerkleCapacity32 where
  historicMerkleTree claims : 32

  entry writeHashIndex uses historicCapacityWriteInputs where
    insertHashIndex claims at disclose(position) := disclose(leafHash)
    isFull claims as full
    return fullStatus : Bool := full
  end

  entry fullStatus uses historicCapacityNoInputs where
    isFull claims as full
    return fullStatus : Bool := full
  end

  entry checkDigest uses historicCapacityRootInputs where
    checkRoot claims against disclose(expectedRoot) as known
    return knownRoot : Bool := known
  end
end

#guard (NativeHistoricMerkleCapacity32.validate Capabilities.source).isOk
#guard NativeHistoricMerkleCapacity32.entrypoints.length == 3
#guard NativeHistoricMerkleCapacity32.entrypoints.all fun entrypoint =>
  (Backend.Native.expectedEntrypoint NativeHistoricMerkleCapacity32.state entrypoint).isOk &&
    (Backend.Zkir.lowerEntrypoint NativeHistoricMerkleCapacity32.state entrypoint).isOk
