import Noctium.Frontend

open scoped Noctium
open Noctium

private abbrev signatureWire := Crypto.Ed25519Signature.codec

noctium_witness maximumMessageSignature() : Payload signatureWire

noctium_witness_circuit checkMaximumMessage using signatureWire where
  public message : Bytes 960
  public changedMessage : Bytes 960
  public key : Curve25519Point
  let {r := signatureR, s := signatureS} := witness maximumMessageSignature()
  output valid : Bool := disclose(ed25519Verify(message, signatureR, signatureS, key))
  output changedValid : Bool := disclose(ed25519Verify(changedMessage, signatureR, signatureS, key))
end

noctium_contract Ed25519MaximumMessage where
  entry verify uses checkMaximumMessage where
    return signatureValid : Bool := valid
    return changedSignatureValid : Bool := changedValid
  end
end
