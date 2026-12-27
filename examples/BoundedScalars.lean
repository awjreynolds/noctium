import Noctium.Frontend
open scoped Noctium

noctium_circuit boundedRelation where
  public expected : UIntRange 511
  private left : UInt 8
  private right : UInt 8
  let sum : UIntRange 511 := add(left, right)
  assert eq(sum, expected), "sum does not match expected"
  output result : UIntRange 511 := expected
end

noctium_contract BoundedScalars where
  cell total : UIntRange 511
  entry apply uses boundedRelation where
    read total as old
    assert eq(old, 0), "old must be 0"
    write total := result
  end
end
