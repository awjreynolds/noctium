import Noctium.Frontend

open scoped Noctium

noctium_circuit boundedUintCellSum where
  private left : UInt 8
  private right : UInt 8
  output sum : UIntRange 511 := disclose(add(left, right))
end

noctium_circuit boundedUintCellRead where
end

noctium_contract BoundedUintCell where
  cell total : UIntRange 511
  entry storeSum uses boundedUintCellSum where
    write total := sum
    return result : UIntRange 511 := sum
  end
  entry readSum uses boundedUintCellRead where
    read total as stored
    return result : UIntRange 511 := disclose(stored)
  end
end
