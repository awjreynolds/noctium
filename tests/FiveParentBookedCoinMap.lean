import Noctium.Disclosure
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit fiveParentBookedCoinMapPath where
  public owner : Bytes32
  public group : Bytes32
end

noctium_circuit fiveParentBookedCoinMapStore where
  public owner : Bytes32
  public group : Bytes32
  public key : Bytes32
  private nonce : Bytes32
  private color : Bytes32
  private amount : UInt 128
  private isContract : Bool
  private recipient : Bytes32
end

noctium_contract FiveParentBookedCoinMap where
  tree coins : Bytes32 => Bytes32 => Bytes32 => Bytes32 => Bytes32 => Bytes32 =>
    struct Coin {
      nonce : Bytes32
      color : Bytes32
      value : UInt 128
      mtIndex : UInt 64
    }

  entry setup uses fiveParentBookedCoinMapPath where
    reset coins[owner]
    reset coins[owner][group]
    reset coins[owner][group][group]
    reset coins[owner][group][group][group]
    reset coins[owner][group][group][group][group]
  end

  entry store uses fiveParentBookedCoinMapStore where
    insertShieldedCoinMap(coins[owner][group][group][group][group], key,
      disclose(nonce), disclose(color), disclose(amount), disclose(isContract),
      disclose(recipient))
  end
end

#guard FiveParentBookedCoinMap.entrypoints.length == 2
#guard FiveParentBookedCoinMap.entrypoints.all fun entrypoint =>
  (entrypoint.validate Capabilities.source FiveParentBookedCoinMap.state).isOk &&
    (Backend.Native.expectedEntrypoint FiveParentBookedCoinMap.state entrypoint).isOk &&
    (Backend.Zkir.lowerEntrypoint FiveParentBookedCoinMap.state entrypoint).isOk
