import Terms
open scoped Noctium

/- Callee team. The page docs/development/exercises/composition.md states what the operation must do.
Keep the names and types of the inputs, the cell and the entrypoint. -/
noctium_circuit takeInputs where
  private count : UInt 32
end

noctium_contract Quota where
  cell left : UInt 32
  constructor(left : UInt 32) where initialize left := left end
  entry take uses takeInputs arguments [count] where
    read left as available
  end
end

noctium_implements Quota implements QuotaCall
