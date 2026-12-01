import Noctium.Frontend

open scoped Noctium
open Noctium

private abbrev k1Wire := Crypto.Secp256k1EcdsaSignature.codec
private abbrev r1Wire := Crypto.Secp256r1EcdsaSignature.codec

noctium_witness_circuit namedEcdsaEcho using k1Wire, r1Wire where
  private k1 : Payload k1Wire
  private r1 : Payload r1Wire
  output k1Result := disclose(k1)
  output r1Result := disclose(r1)
end

noctium_contract NamedECDSACorpus where
  entry echo uses namedEcdsaEcho where
    return k1Result
    return r1Result
  end
end
