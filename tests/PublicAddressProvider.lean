import Noctium.Frontend
import Noctium.Midnight.PublicAddress

open scoped Noctium
open Noctium

namespace PublicAddressProvider

open Noctium.Midnight

noctium_witness loadAddress() : Payload PublicAddress.codec

noctium_witness_circuit fromProvider using PublicAddress.codec where
  let address := witness loadAddress()
  output returned := disclose(address)
end

/-- undisclosed private provider result 'PublicAddressProvider.loadAddress' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsUndisclosedProviderAddress using PublicAddress.codec where
  let address := witness loadAddress()
  output returned := address
end

noctium_contract PublicAddressProvider where
  entry fetch uses fromProvider where
    return returned
  end
end

end PublicAddressProvider
