import Noctium.Frontend

open scoped Noctium

noctium_circuit gateInputs where
  private code : Bytes32
end

noctium_contract Gate where
  sealed cell lock : Bytes32
  cell visits : UInt 32
  constructor(codeHash : Bytes32) where
    initialize lock := codeHash
    initialize visits := 0
  end
  entry enter uses gateInputs where
    read lock as expected
    read visits as before
    assert boolAnd(eq(persistentHash32(code), expected), before < 1000), "wrong code or gate closed"
    let next := cast(UInt 32, add(before, uint(1)))
    write visits := next
    return count : UInt 32 := next
  end
end
