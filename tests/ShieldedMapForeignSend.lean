import Noctium.Backend.Impact
import Noctium.Compiler
import Noctium.Disclosure
import Noctium.Frontend

open scoped Noctium
open Noctium

private def foreignContractWire : Helpers.Wire.Codec := {
  payload := .structure "Noctium.Midnight.ContractAddress"
  frameBytes := 32
  composites := {structures := [{
    id := "Noctium.Midnight.ContractAddress"
    fields := [{name := "bytes", type := .bytes 32}]
  }]}
}

noctium_witness_circuit foreignSendInputs using foreignContractWire where
  private nonce : Bytes32
  private sendAmount : UInt 128
  private target : Payload foreignContractWire
  output foreignRecipient : Bytes32 := disclose(encode(foreignContractWire, target))
end

noctium_contract ShieldedMapForeignSend where
  tree pot : Bytes32 => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }

  entry send uses foreignSendInputs arguments [nonce, sendAmount, target] where
    sendShieldedToContractFromMap(pot, disclose(nonce), disclose(sendAmount), foreignRecipient)
  end
end

private def foreignSendEntry : Entrypoint :=
  match ShieldedMapForeignSend.entrypoints with
  | selected :: _ => selected
  | [] => {name := "missing", circuit := {name := "missing"}}

#guard foreignSendEntry.name == "send"
#guard foreignSendEntry.effects.length == 8
#guard match foreignSendEntry.effects with
  | [.readCompositePath "pot" _ _ _ _, .require _, .readContractAddress _,
      .sendShieldedFromMap "pot" _ _ _ _ _ _ _root_.Bool.true,
      .removePath "pot" _, .memberPath "pot" _ _, .require _,
      .receiveShieldedToMap "pot" _ _ _ _ _] => _root_.Bool.true
  | _ => _root_.Bool.false
#guard (Disclosure.entrypoint foreignSendEntry).isOk
#guard (foreignSendEntry.validate Capabilities.source ShieldedMapForeignSend.state).isOk
#guard match Backend.Impact.lower ShieldedMapForeignSend.state foreignSendEntry with
  | .ok plan => plan.operations.any fun operation =>
      match operation with
      | .sendShieldedFromMap _ _ _ _ _ _ _ _ _root_.Bool.true => _root_.Bool.true
      | _ => _root_.Bool.false
  | .error _ => _root_.Bool.false

noctium_circuit foreignRawInputs where
  private nonce : Bytes32
  private sendAmount : UInt 128
  private target : Bytes32
end

/-- sendShieldedToContractFromMap requires ContractAddress -/
#guard_msgs (substring := true) in
noctium_contract ForeignSendWithoutTypedRecipient where
  tree pot : Bytes32 => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }
  entry send uses foreignRawInputs where
    sendShieldedToContractFromMap(pot, disclose(nonce), disclose(sendAmount), disclose(target))
  end
end
