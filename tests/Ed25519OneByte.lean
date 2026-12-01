import Noctium.Frontend

open scoped Noctium
open Noctium

private abbrev signatureWire := Crypto.Ed25519Signature.codec

noctium_witness oneByteSignature() : Payload signatureWire

noctium_witness_circuit checkOneByte using signatureWire where
  public message : Bytes 1
  public changedMessage : Bytes 1
  public key : Curve25519Point
  let {r := signatureR, s := signatureS} := witness oneByteSignature()
  output valid : Bool := disclose(ed25519Verify(message, signatureR, signatureS, key))
  output changedValid : Bool := disclose(ed25519Verify(changedMessage, signatureR, signatureS, key))
end

noctium_contract Ed25519OneByte where
  entry verify uses checkOneByte where
    return signatureValid : Bool := valid
    return changedSignatureValid : Bool := changedValid
  end
end
