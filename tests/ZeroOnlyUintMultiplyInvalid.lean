import Noctium.Frontend

open scoped Noctium

noctium_circuit oversizedUintMultiply where
  private value : UInt 248
  private factor : UInt 2
  output product : UInt 248 := disclose(mul(value, factor))
end
