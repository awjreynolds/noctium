import Noctium.Frontend

open scoped Noctium

noctium_circuit cellsInputs where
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
  sealed cell layout : UInt 16

  constructor() where
    initialize layout := uint(512)
  end

  entry cells uses cellsInputs where
    read layout as version
    assert eq(version, uint(512)), "check failed: eq(version, uint(512))"
    read c0 as currentFirst
    read c15 as currentLast
    return first : UInt 8 := currentFirst
    return last : UInt 8 := currentLast
  end
end
