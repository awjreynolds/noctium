import Noctium.Frontend

open scoped Noctium

noctium_circuit storeInputs where
  public newLow : UInt 8
  public newHigh : UInt 8
  public split : Bool
end

/- Version 1 with an optional checkpoint. A layout migration refuses it, even though everything
else about it is valid. -/
noctium_contract ByteTotal where
  cell low : UInt 8
  cell high : UInt 8

  entry store uses storeInputs where
    write low := newLow
    when split checkpoint
    write high := newHigh
  end
end
