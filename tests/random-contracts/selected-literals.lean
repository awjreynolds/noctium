import Noctium.Frontend
open scoped Noctium

noctium_circuit Inputs0 where
  public a0 : Bool
end

noctium_contract Subject where
  map f0 : Bytes32 => UInt 8
  cell f1 : UInt 8
  entry e0 uses Inputs0 where
    member f0[concatBytes(select(a0, bytes(1, "x"), bytes(1, "x")), bytes(31, "zz"))] as known0
    write f1 := byteAt(select(a0, bytes(4, "abcd"), bytes(4, "abcd")), 2)
    return out0 : Bool := known0
  end
end
