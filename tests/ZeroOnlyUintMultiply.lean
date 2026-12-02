import Noctium.Frontend

open scoped Noctium

noctium_circuit zeroOnlyUintMultiply where
  private value : UInt 248
  private zero : UInt 0
  output product : UInt 0 := disclose(mul(value, zero))
end

noctium_circuit widenedUintMultiply where
  private value : UInt 248
  private factor : UInt 2
  output product : Native := disclose(mul(cast(Native, value), cast(Native, factor)))
end

noctium_contract ZeroOnlyUintMultiply where
  entry compare uses zeroOnlyUintMultiply where
    return result : UInt 0 := product
  end
  entry widen uses widenedUintMultiply where
    return result : Native := product
  end
end
