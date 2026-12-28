import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit ordinaryOwner where
  private owner : Bytes32
end

noctium_circuit ordinarySeed where
  private owner : Bytes32
  private leaf : Native
end

noctium_circuit ordinaryHashAt where
  private owner : Bytes32
  private position : UInt 64
  private leafHash : Bytes32
end

noctium_circuit ordinaryFieldAt where
  private owner : Bytes32
  private position : UInt 64
  private leaf : Native
end

noctium_circuit ordinaryDefaultAt where
  private owner : Bytes32
  private position : UInt 64
end

noctium_circuit ordinaryInspect where
  private owner : Bytes32
  private digest : Native
end

noctium_contract OrdinaryIndexedReset where
  tree ordinary : Bytes32 => MerkleTree 2 of Native

  entry setup uses ordinaryOwner where
    reset ordinary[disclose(owner)]
  end

  entry seedAdjacent uses ordinarySeed where
    insertField ordinary[disclose(owner)] := disclose(leaf)
  end

  entry sparseHash uses ordinaryHashAt where
    insertHashIndex ordinary[disclose(owner)] at disclose(position) := disclose(leafHash)
  end

  entry overwrite uses ordinaryFieldAt where
    insertFieldIndex ordinary[disclose(owner)] at disclose(position) := disclose(leaf)
  end

  entry defaultIndex uses ordinaryDefaultAt where
    insertLeafDefault ordinary[disclose(owner)] at disclose(position)
  end

  entry fullReset uses ordinaryOwner where
    reset ordinary[disclose(owner)]
  end

  entry inspect uses ordinaryInspect where
    checkRoot ordinary[disclose(owner)] against disclose(digest) as known
    isFull ordinary[disclose(owner)] as full
    return knownRoot : Bool := known
    return fullStatus : Bool := full
  end
end

#guard OrdinaryIndexedReset.entrypoints.length == 7
#guard OrdinaryIndexedReset.entrypoints.all fun entrypoint =>
  (Backend.Native.expectedEntrypoint OrdinaryIndexedReset.state entrypoint).isOk &&
    (Backend.Zkir.lowerEntrypoint OrdinaryIndexedReset.state entrypoint).isOk
