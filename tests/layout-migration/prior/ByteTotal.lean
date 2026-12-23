import Noctium.Frontend

open scoped Noctium

noctium_circuit storeInputs where
  public newLow : UInt 8
  public newHigh : UInt 8
end

noctium_circuit totalInputs where
end

-- Version 1 keeps one total as two bytes.
noctium_contract ByteTotal where
  cell low : UInt 8
  cell high : UInt 8

  entry store uses storeInputs where
    write low := newLow
    write high := newHigh
  end

  entry total uses totalInputs where
    read low as lowByte
    read high as highByte
    return value : UInt 16 :=
      cast(UInt 16, add(lowByte, mul(highByte, uint(256))))
  end
end
