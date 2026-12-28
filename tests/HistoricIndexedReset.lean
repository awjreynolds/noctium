import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit historicOwner where
  private owner : Bytes32
end

noctium_circuit historicHashAt where
  private owner : Bytes32
  private position : UInt 64
  private leafHash : Bytes32
end

noctium_circuit historicLeafAt where
  private owner : Bytes32
  private position : UInt 64
  private leaf : Bool
end

noctium_circuit historicDefaultAt where
  private owner : Bytes32
  private position : UInt 64
end

noctium_circuit historicInspect where
  private owner : Bytes32
  private digest : Native
end

noctium_contract HistoricIndexedReset where
  tree archives : Bytes32 => HistoricMerkleTree 2 of Bool

  entry setup uses historicOwner where
    reset archives[disclose(owner)]
  end

  entry seedSibling uses historicOwner where
    insertLeaf archives[disclose(owner)] := true
  end

  entry sparseHash uses historicHashAt where
    insertHashIndex archives[disclose(owner)] at disclose(position) := disclose(leafHash)
  end

  entry overwrite uses historicLeafAt where
    insertLeafIndex archives[disclose(owner)] at disclose(position) := disclose(leaf)
  end

  entry defaultIndex uses historicDefaultAt where
    insertLeafDefault archives[disclose(owner)] at disclose(position)
  end

  entry fullReset uses historicOwner where
    reset archives[disclose(owner)]
  end

  entry inspect uses historicInspect where
    checkRoot archives[disclose(owner)] against disclose(digest) as known
    isFull archives[disclose(owner)] as full
    return knownRoot : Bool := known
    return fullStatus : Bool := full
  end
end

#guard HistoricIndexedReset.entrypoints.length == 7
#guard HistoricIndexedReset.entrypoints.all fun entrypoint =>
  (Backend.Native.expectedEntrypoint HistoricIndexedReset.state entrypoint).isOk &&
    (Backend.Zkir.lowerEntrypoint HistoricIndexedReset.state entrypoint).isOk
