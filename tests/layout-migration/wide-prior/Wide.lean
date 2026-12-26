import Noctium.Frontend

open scoped Noctium

noctium_circuit storeInputs where
  public first : UInt 8
  public last : UInt 8
end

noctium_contract Wide where
  cell c0 : UInt 8
  cell c1 : UInt 8
  cell c2 : UInt 8
  cell c3 : UInt 8
  cell c4 : UInt 8
  cell c5 : UInt 8
  cell c6 : UInt 8
  cell c7 : UInt 8
  cell c8 : UInt 8
  cell c9 : UInt 8
  cell c10 : UInt 8
  cell c11 : UInt 8
  cell c12 : UInt 8
  cell c13 : UInt 8
  cell c14 : UInt 8
  cell c15 : UInt 8
  cell layout : UInt 9

  entry store uses storeInputs where
    write c0 := first
    write c15 := last
  end
end
