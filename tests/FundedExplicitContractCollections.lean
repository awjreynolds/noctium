import Noctium.Disclosure
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit fundedExplicitContractBookInputs where
  public domain : Bytes32
  private nonce : Bytes32
  private color : Bytes32
  public recipient : Bytes32
end

noctium_circuit fundedExplicitContractAcceptInputs where
  private nonce : Bytes32
  private color : Bytes32
end

noctium_contract FundedExplicitContractCollections where
  cell coinSlot : struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }
  set coinSet : struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }
  list coinList : struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }
  tree seedPot : Bytes32 => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }

  entry accept uses fundedExplicitContractAcceptInputs where
    receiveShieldedToMap(seedPot, disclose(nonce), disclose(color), 5)
  end

  entry book uses fundedExplicitContractBookInputs where
    mintShielded(domain, 5)
    writeShieldedCoinCell(coinSlot, disclose(nonce), disclose(color), 5,
      true, recipient)
    insertShieldedCoinSet(coinSet, disclose(nonce), disclose(color), 5,
      true, recipient)
    pushFrontCoin(coinList, disclose(nonce), disclose(color), 5,
      true, recipient)
  end
end

#guard FundedExplicitContractCollections.entrypoints.length == 2
#guard FundedExplicitContractCollections.entrypoints.all fun entrypoint =>
  (entrypoint.validate Capabilities.source FundedExplicitContractCollections.state).isOk &&
    (Backend.Native.expectedEntrypoint FundedExplicitContractCollections.state entrypoint).isOk &&
    (Backend.Zkir.lowerEntrypoint FundedExplicitContractCollections.state entrypoint).isOk
