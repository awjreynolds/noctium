import Noctium.Frontend

open scoped Noctium

noctium_circuit zeroWidthByteToField where
  public raw : Bytes 0
  output bad : Native := fromBytesChecked(Native, raw)
end
