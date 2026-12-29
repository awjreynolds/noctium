import Noctium.Frontend
open scoped Noctium

noctium_uint_type Amount := UInt 8

noctium_circuit Inputs0 where
  public a0 : Amount
  public a1 : Amount
end

noctium_circuit Inputs1 where
  public a0 : Amount
  public a1 : Amount
  let v0 : Bool := eq(mul(a0, a1), a0)
end

noctium_contract Subject where
  cell f0 : UInt 8
  entry e0 uses Inputs0 where
    if eq(add(a0, a1), a0) then { } else { }
    write f0 := 7
  end
  entry e1 uses Inputs1 where
    write f0 := 7
  end
  entry e2 uses Inputs0 where
    let v1 := add(a0, a1) < a0
    write f0 := 7
  end
end
