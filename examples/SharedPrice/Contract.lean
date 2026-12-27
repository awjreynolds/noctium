import Noctium.Frontend
open scoped Noctium

noctium_circuit repriceInputs where
  public seen : UInt 32
  public next : UInt 32
end

noctium_contract SharedPrice where
  cell price : UInt 32
  constructor() where
    initialize price := 5
  end
  entry reprice uses repriceInputs where
    read price as current
    assert eq(current, seen), "stale price"
    write price := next
  end
end
