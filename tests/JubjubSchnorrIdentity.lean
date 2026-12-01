import Noctium.Frontend

open scoped Noctium
open Noctium

private abbrev signatureWire := Crypto.JubjubSchnorrSignature.codec

noctium_witness namedSignature() : Payload signatureWire

noctium_witness_circuit checkNamedSchnorr using signatureWire where
  public message0 : Native
  public changedMessage0 : Native
  public message1 : Native
  public key : JubjubPoint
  let {announcement := signedAnnouncement, response := signedResponse} :=
    witness namedSignature()
  output valid : Bool := disclose(jubjubSchnorrVerify(
    [message0, message1], signedAnnouncement, signedResponse, key))
  output changedValid : Bool := disclose(jubjubSchnorrVerify(
    [changedMessage0, message1], signedAnnouncement, signedResponse, key))
end

noctium_contract JubjubSchnorrIdentity where
  entry verify uses checkNamedSchnorr where
    return signatureValid : Bool := valid
    return changedSignatureValid : Bool := changedValid
  end
end
