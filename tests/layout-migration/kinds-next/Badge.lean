import Noctium.Frontend

open scoped Noctium

noctium_circuit cellsInputs where
end

noctium_contract Badge where
  cell count : UInt 16
  cell flags : UInt 8
  cell level : UInt 8
  cell owner : Bytes 32
  cell label : Bytes 32
  cell note : OpaqueBytes
  cell title : OpaqueString

  constructor() where
  end

  entry cells uses cellsInputs where
    read count as currentCount
    read flags as currentFlags
    read level as currentLevel
    read owner as currentOwner
    read label as currentLabel
    return shownCount : UInt 16 := currentCount
    return shownFlags : UInt 8 := currentFlags
    return shownLevel : UInt 8 := currentLevel
    return shownOwner : Bytes 32 := currentOwner
    return shownLabel : Bytes 32 := currentLabel
  end
end
