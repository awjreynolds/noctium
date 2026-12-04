import Noctium.Frontend

open scoped Noctium
open Noctium

namespace ZswapCoinPublicKeyEchoFixture

private def keyWire : Helpers.Wire.Codec := {
  payload := .structure "Noctium.Midnight.ZswapCoinPublicKey"
  frameBytes := 32
  composites := {structures := [{
    id := "Noctium.Midnight.ZswapCoinPublicKey"
    fields := [{name := "bytes", type := .bytes 32}]
  }]}
}

noctium_witness_circuit echoKey using keyWire where
  public key : Payload keyWire
  output echoed := key
end

noctium_contract ZswapCoinPublicKeyEcho where
  entry echoKey uses echoKey where
    return echoed
  end
end

#guard keyWire.frameBytes == 32

end ZswapCoinPublicKeyEchoFixture
