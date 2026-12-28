import Noctium.Compile.Witness
import Noctium.Frontend
import Noctium.Midnight.PublicAddress

open scoped Noctium
open Noctium.Midnight

private def issuerWire := ContractAddress.codec
private def userWire := UserAddress.codec

noctium_witness_circuit typedTokenIssuer using issuerWire where
  public domain : Bytes32
  public issuer : Payload issuerWire
  output derived : Bytes32 := disclose(tokenType(domain, encode(issuerWire, issuer)))
end

#guard (Noctium.Witness.compile typedTokenIssuer.__program
  "noctium.witness-circuit.typedTokenIssuer.v1").isOk

/-- error: encode requires the payload type of codec 'issuerWire' -/
#guard_msgs in
noctium_witness_circuit wrongTokenIssuer using issuerWire, userWire where
  public domain : Bytes32
  public issuer : Payload userWire
  output derived : Bytes32 := disclose(tokenType(domain, encode(issuerWire, issuer)))
end
