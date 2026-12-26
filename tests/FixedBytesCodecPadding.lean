import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit normalizeFixedBytes where
  public frame : Bytes 35
  let exact : Bytes 32 := deserialize(Bytes 32, frame)
  output decoded : Bytes 32 := disclose(exact)
  output canonical : Bytes 35 := disclose(serialize(exact, 35))
end

noctium_contract FixedBytesCodecPadding where
  entry normalize uses normalizeFixedBytes where
    return decodedValue : Bytes 32 := decoded
    return canonicalFrame : Bytes 35 := canonical
  end
end
