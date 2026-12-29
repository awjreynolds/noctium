import Noctium.Frontend
open scoped Noctium

noctium_witness_circuit Inputs0 where
  private a0 : UIntRange 1
  public a1 : UInt 8
  let v0 : Bytes 63 := disclose(concatBytes(bytes(42, ""), bytes(21, "abcdefghijklmnopqrstu")))
  let v1 : UInt 1 := fromBytes(UInt 1, toBytes(field(some(cast(UInt 1, 0)), value), 2))
  output o0 : UIntRange 1 := disclose(elementAt(tuple(cast(UInt 16, v1), a0), 1))
  output o1 : Bool := true
end

noctium_contract Subject where
  cell f0 : Native
  entry e0 uses Inputs0 where
    if copyValue(o1) then {
    } else {
    }
    read f0 as r2
    write f0 := r2
    read f0 as r3
    assert boolAnd(eq(0, a1), o1), "assertion 0"
  end
end
