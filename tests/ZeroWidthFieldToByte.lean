import Noctium.Frontend

open scoped Noctium

noctium_circuit zeroWidthFieldToByte where
  public value : Native
  output bad : Bytes 0 := toBytes(value, 0)
end
