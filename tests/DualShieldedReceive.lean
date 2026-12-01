import Noctium.Backend.Impact
import Noctium.Disclosure
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit dualReceiveInputs where
  private nonceA : Bytes32
  private nonceB : Bytes32
  private color : Bytes32
  private amountA : UInt 128
  private amountB : UInt 128
end

noctium_contract DualShieldedReceive where
  tree pot : Bytes32 => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }

  entry receiveTwo uses dualReceiveInputs where
    receiveShieldedToMap(pot, disclose(nonceA), disclose(color), disclose(amountA))
    receiveShieldedToMap(pot, disclose(nonceB), disclose(color), disclose(amountB))
  end
end

private def receiveTwoEntry : Entrypoint :=
  DualShieldedReceive.entrypoints.find? (·.name == "receiveTwo") |>.getD
    {name := "missing", circuit := {name := "missing"}}

#guard receiveTwoEntry.name == "receiveTwo"
#guard (Disclosure.entrypoint receiveTwoEntry).isOk
#guard (receiveTwoEntry.validate Capabilities.source DualShieldedReceive.state).isOk
#guard match Backend.Impact.lower DualShieldedReceive.state receiveTwoEntry with
  | .ok plan =>
    (plan.operations.filter fun operation =>
      match operation with
      | .receiveShieldedToMap .. => _root_.Bool.true
      | _ => _root_.Bool.false).length == 2
  | .error _ => _root_.Bool.false
