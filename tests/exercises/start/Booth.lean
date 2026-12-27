import Terms
open scoped Noctium

/- Caller team. The page docs/development/exercises/composition.md states what the operation must do.
Keep the names and types of the inputs, the cells and the entrypoint. -/
noctium_circuit sellInputs where
  private opening : Native
  private count : UInt 32
end

noctium_contract Booth where
  cell quota : Bytes32
  cell sold : UInt 32
  constructor(quota : Bytes32) where initialize quota := quota end
  entry sell uses sellInputs where
    read quota as target
    read sold as previous
  end
end
