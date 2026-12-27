import Noctium.Frontend

open scoped Noctium

noctium_circuit eventAssertionInputs where
  public allowed : Bool
end

noctium_contract EventAssertionRollback where
  cell count : UInt 8

  entry pauseThenAssert uses eventAssertionInputs where
    write count := uint(1)
    emitEvent(Paused)
    assert allowed, "allowed must hold"
    emitEvent(Unpaused)
  end
end
