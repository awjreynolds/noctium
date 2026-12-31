import Noctium
open scoped Noctium

noctium_circuit balanceInputs where
  /-- The account that is asked for. Everyone sees it. -/
  public account : UInt 8
end

noctium_circuit pauseInputs where
  private secret : Bytes32
end

/-- One stored balance that anyone may ask for, and a pause that announces itself. -/
noctium_contract Pausable where
  /-- Hash of the secret that pauses. Fixed. -/
  sealed cell guardian : Bytes32
  /-- False until the pause, then true for ever. -/
  cell paused : Bool
  /-- Tokens held for each account number. -/
  map balances : UInt 8 => UInt 32
  constructor(guardianHash : Bytes32, holder : UInt 8, supply : UInt 32) where
    initialize guardian := guardianHash
    initialize paused := false
    insert balances[disclose(holder)] := disclose(supply)
  end
  /-- Anyone may ask for the balance of a known account. -/
  entry balanceOf uses balanceInputs where
    member balances[account] as known
    assert known, "unknown account"
    when known read balances[account] as held
    return balance : UInt 32 := held
  end
  /-- The guardian may pause once. The call emits the event `Paused`. -/
  entry pause uses pauseInputs where
    read guardian as expected
    assert persistentHash32(secret) == expected, "not the guardian"
    read paused as stopped
    assert boolNot(stopped), "already paused"
    write paused := true
    emitEvent(Paused)
  end
end
