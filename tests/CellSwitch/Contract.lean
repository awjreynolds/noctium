import Noctium.Frontend

open scoped Noctium

noctium_circuit switchInputs where
  private code : Bytes32
end

noctium_circuit lookInputs where
end

noctium_contract Switch where
  sealed cell lock : Bytes32
  cell opened : Bool
  cell level : UInt 8
  constructor(codeHash : Bytes32) where
    initialize lock := codeHash
    initialize opened := false
    initialize level := 0
  end
  entry switchOn uses switchInputs where
    read lock as expected
    read opened as before
    assert eq(persistentHash32(code), expected), "wrong code"
    assert eq(before, false), "already open"
    write opened := true
    write level := 5
  end
  entry look uses lookInputs where
    read opened as current
    return answer : Bool := current
  end
end
