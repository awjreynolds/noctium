import Noctium.Frontend
import Noctium.Midnight.ShieldedCoinInfo

open scoped Noctium
open Noctium

namespace UnqualifiedShieldedCoinInfoEcho

private def coinWire : Helpers.Wire.Codec := Noctium.Midnight.ShieldedCoinInfo.codec

noctium_witness_circuit echoCoin using coinWire where
  public coin : Payload coinWire
  output echoed := coin
end

noctium_contract UnqualifiedShieldedCoinInfoEcho where
  entry echo uses echoCoin where
    return echoed
  end
end

#guard coinWire.frameBytes == 80

end UnqualifiedShieldedCoinInfoEcho
