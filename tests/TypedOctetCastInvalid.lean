import Noctium.Frontend

open scoped Noctium

noctium_witness_circuit incompatibleOctet where
  public wide : UInt 16
  output bytes : Bytes 1 := disclose(packBytes(wide))
end
