import Noctium.Frontend
open scoped Noctium

noctium_circuit Inputs0 where
  public a0 : UInt 8
  public a1 : UIntRange 1
  assert eq(mul(a0, 3), mul(3, a0)), "factors"
  assert eq(add(a0, 3), add(3, a0)), "terms"
  assert eq(mul(a0, 0), mul(a1, a1)), "zero"
  output o0 : Bool := eq(mul(a0, 2), mul(3, a0))
end

noctium_contract Subject where
  cell f0 : UInt 16
  entry e0 uses Inputs0 where
    when eq(mul(a0, 5), mul(5, a0)) write f0 := select(o0, mul(a0, 3), mul(3, a0))
  end
end
