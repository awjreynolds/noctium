import Noctium.Disclosure
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit fundedWalletBookedCoinRootsInputs where
  public domain : Bytes32
  private nonce : Bytes32
  public amount : UInt 64
  public recipient : Bytes32
end

noctium_contract FundedWalletBookedCoinRoots where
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

  entry mintToWallet uses fundedWalletBookedCoinRootsInputs where
    readSelf as own
    mintShielded(domain, amount)
    writeShieldedCoinCell(coinSlot, disclose(nonce),
      disclose(persistentHashVector32([
        bytes32("midnight:derive_token"), domain, own])),
      cast(UInt 128, amount), false, disclose(recipient))
    insertShieldedCoinSet(coinSet, disclose(nonce),
      disclose(persistentHashVector32([
        bytes32("midnight:derive_token"), domain, own])),
      cast(UInt 128, amount), false, disclose(recipient))
    pushFrontCoin(coinList, disclose(nonce),
      disclose(persistentHashVector32([
        bytes32("midnight:derive_token"), domain, own])),
      cast(UInt 128, amount), false, disclose(recipient))
  end
end

private def walletBookedEntry : Entrypoint :=
  (FundedWalletBookedCoinRoots.entrypoints.find? (·.name == "mintToWallet")).getD
    {name := "missing", circuit := {name := "missing"}}

#guard FundedWalletBookedCoinRoots.entrypoints.length == 1
#guard (walletBookedEntry.validate Capabilities.source FundedWalletBookedCoinRoots.state).isOk
#guard (Disclosure.entrypoint walletBookedEntry).isOk
#guard walletBookedEntry.effectGuards.all Option.isNone
