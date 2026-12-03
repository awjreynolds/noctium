import Noctium.Frontend
import Noctium.Disclosure

open scoped Noctium
open Noctium

noctium_circuit invalidZeroWidthConcat where
  public empty0 : Bytes 0
  public payload3 : Bytes 3
  output emptyThenPayload : Bytes 3 := disclose(concatBytes(empty0, payload3))
  output payloadThenEmpty : Bytes 3 := disclose(concatBytes(payload3, empty0))
  output bothEmpty : Bytes 0 := disclose(concatBytes(empty0, empty0))
end

noctium_contract NativeZeroWidthConcatInvalid where
  entry concatenate uses invalidZeroWidthConcat where
    return leftResult : Bytes 2 := emptyThenPayload
    return rightResult : Bytes 3 := payloadThenEmpty
    return emptyResult : Bytes 0 := bothEmpty
  end
end
