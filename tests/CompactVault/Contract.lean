import Noctium
open scoped Noctium

noctium_circuit depositInputs where
  public account : Bytes32
  public amount : UInt 64
end

noctium_circuit withdrawInputs where
  private secret : Bytes32
  public amount : UInt 64
  output account : Bytes32 := disclose(persistentHash32(secret))
end

noctium_contract Vault where
  sealed cell limit : UInt 64
  cell latest : UInt 64
  map balances : Bytes32 => UInt 64
  constructor(maxBalance : UInt 64) where
    initialize limit := maxBalance
  end
  entry deposit uses depositInputs where
    read limit as max
    member balances[account] as known
    when known read balances[account] as old
    assert add(old, amount) <= max, "account limit exceeded"
    when add(old, amount) <= max insert balances[account] := cast(UInt 64, add(old, amount))
    write latest := amount
  end
  entry withdraw uses withdrawInputs where
    read balances[account] as held
    assert amount <= held, "insufficient balance"
    when amount <= held insert balances[account] := held - amount
  end
end
