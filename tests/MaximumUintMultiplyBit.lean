import Noctium.Frontend

open scoped Noctium

noctium_circuit maximumUintMultiplyBit where
  private value : UInt 248
  private bit : UInt 1
  output product : UInt 248 := disclose(mul(value, bit))
end

noctium_contract MaximumUintMultiplyBit where
  entry multiply uses maximumUintMultiplyBit where
    return result : UInt 248 := product
  end
end
