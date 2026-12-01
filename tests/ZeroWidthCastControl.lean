import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit zeroWidthRoundTrip where
  public value : Bytes 1
  output bytesValue : Bytes 1 := disclose(toBytes(fromBytesChecked(Native, value), 1))
end

noctium_circuit ordinaryZeroBytes where
  public value : Bytes 0
  output unchanged : Bytes 0 := disclose(value)
end

noctium_contract ZeroWidthCastControl where
  entry roundTrip uses zeroWidthRoundTrip where
    return result : Bytes 1 := bytesValue
  end
  entry ordinaryZero uses ordinaryZeroBytes where
    return result : Bytes 0 := unchanged
  end
end

private def zeroWidthContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by cast control"
}

#guard match zeroWidthRoundTrip.run zeroWidthContext [("value", .bytes 1 [255])] with
  | .ok [("bytesValue", .bytes 1 [255])] => _root_.Bool.true
  | _ => _root_.Bool.false
#guard match ordinaryZeroBytes.run zeroWidthContext [("value", .bytes 0 [])] with
  | .ok [("unchanged", .bytes 0 [])] => _root_.Bool.true
  | _ => _root_.Bool.false
