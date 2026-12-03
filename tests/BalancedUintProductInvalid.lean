import Noctium.Frontend

open scoped Noctium

noctium_circuit balancedUintProduct where
  private left : UInt 125
  private right : UInt 124
  output product : UInt 248 := disclose(mul(left, right))
end

noctium_contract BalancedUintProduct where
  entry multiply uses balancedUintProduct where
    return result : UInt 248 := product
  end
end
