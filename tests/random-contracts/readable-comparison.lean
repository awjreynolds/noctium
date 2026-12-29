import Noctium.Frontend
open scoped Noctium

noctium_witness_circuit Inputs0 where
  public a0 : UInt 8
  public a1 : UInt 8
  if a0 < a1 then
  else
    assert a0 > 10, "too small"
  end
  if sub(20, a1) < 5 then
  end
end

noctium_contract Subject where
  cell f0 : UInt 8
  entry e0 uses Inputs0 where
    write f0 := a0
  end
end
