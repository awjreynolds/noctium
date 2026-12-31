import Noctium.Frontend
open scoped Noctium

noctium_witness findSecret(minimum : UInt 32) : UInt 32

noctium_witness_circuit qualify where
  public minimum : UInt 32
  let secret : UInt 32 := witness findSecret(minimum)
  assert secret > minimum, "below threshold"
  output threshold : UInt 32 := minimum
end

noctium_contract Gate where
  cell last : UInt 32
  entry claim uses qualify where
    write last := threshold
  end
end
