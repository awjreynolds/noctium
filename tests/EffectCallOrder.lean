import Noctium.Frontend

open scoped Noctium

noctium_circuit orderInputs where
  public enabled : Bool
  public left : UInt 16
  public right : UInt 16
  public overrideFlag : Bool
  public flip : Bool
end

noctium_circuit xorInputs where
  public x : Bool
end

noctium_contract EffectCallOrder where
  cell result : Bool
  entry compare uses orderInputs where
    when enabled assert boolOr(left < right, boolXor(overrideFlag, flip)), "out of order"
    when enabled write result := boolXor(true, flip)
  end
  entry repeated uses orderInputs where
    assert left <= right, "out of order"
    when left <= right write result := flip
  end
  entry boundLeft uses xorInputs where
    return resultLeft : Bool := let t := true in boolXor(t, x)
  end
  entry boundRight uses xorInputs where
    return resultRight : Bool := let t := true in boolXor(x, t)
  end
end
