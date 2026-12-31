import Noctium.Frontend

/-! Contracts that the comparison refuses, each with the one change that makes it pass. -/

open scoped Noctium

noctium_circuit withdrawInputs where
  public account : UInt 8
  public amount : UInt 16
end

noctium_circuit flagInputs where
  public open_ : Bool
end

noctium_circuit guardedInputs where
  public open_ : Bool
  public account : UInt 8
  public amount : UInt 16
end

noctium_circuit rangeInputs where
  public step : UIntRange 300
end

noctium_circuit hashInputs where
  public left : Bytes32
end

noctium_contract Walk where
  cell total : UInt 32
  map balances : UInt 8 => UInt 16
  entry withdraw uses withdrawInputs where
    read balances[account] as held
    read total as sum
    assert amount <= held, "insufficient balance"
    when amount <= held insert balances[account] := held - amount
    when amount <= held write total := sum - amount
  end
  entry changed uses withdrawInputs where
    read balances[account] as held
    read total as sum
    assert amount <= held, "insufficient balance"
    when amount <= held insert balances[account] := held - amount
    when amount <= held write total := sum - account
  end
end

noctium_contract Known where
  cell total : UInt 32
  map balances : UInt 8 => UInt 16
  entry withdraw uses withdrawInputs where
    member balances[account] as known
    assert known, "no balance"
    when known read balances[account] as held
    read total as sum
    assert amount <= held, "insufficient balance"
    when amount <= held insert balances[account] := held - amount
    when amount <= held write total := sum - amount
  end
  entry changed uses withdrawInputs where
    member balances[account] as known
    assert known, "no balance"
    when known read balances[account] as held
    read total as sum
    assert amount <= held, "insufficient balance"
    when amount <= held insert balances[account] := held - amount
    when amount <= held write total := sum - account
  end
end

noctium_contract Cast where
  cell total : UInt 32
  map balances : UInt 8 => UInt 16
  entry withdraw uses withdrawInputs where
    read balances[account] as held
    read total as sum
    assert amount <= held, "insufficient balance"
    when amount <= held insert balances[account] := cast(UInt 16, held - amount)
    when amount <= held write total := cast(UInt 32, sum - amount)
  end
  entry changed uses withdrawInputs where
    read balances[account] as held
    read total as sum
    assert amount <= held, "insufficient balance"
    when amount <= held insert balances[account] := cast(UInt 16, held - amount)
    when amount <= held write total := cast(UInt 32, sum - account)
  end
end

noctium_contract Values where
  cell total : UInt 32
  cell last : Bytes32
  entry wide uses rangeInputs where
    write total := step
  end
  entry narrow uses withdrawInputs where
    write total := amount
  end
  entry constant uses withdrawInputs where
    when true write total := amount
  end
  entry conditional uses withdrawInputs where
    when account < 9 write total := amount
  end
  entry flagged uses flagInputs where
    when open_ write total := 5
  end
  entry joined uses hashInputs where
    write last := persistentHash32(reverseBytes32(left))
  end
  entry single uses hashInputs where
    write last := persistentHash32(left)
  end
  entry announce uses hashInputs where
    emitEvent(UnshieldedMint, domainSep := left, tokenType := left, amount := 1)
  end
  entry quiet uses hashInputs where
    emitEvent(Paused)
  end
  entry self uses hashInputs where
    readSelf as own
    write last := own
  end
  entry other uses hashInputs where
    write last := left
  end
  entry tell uses withdrawInputs where
    write total := amount
    return told : UInt 16 := amount
  end
end

noctium_contract Timed where
  sealed cell deadline : UInt 64
  cell seen : Bool
  constructor(d : UInt 64) where
    initialize deadline := d
  end
  entry unused uses flagInputs where
    read deadline as limit
    blockTimeBefore(limit) as early
    write seen := open_
  end
  entry used uses flagInputs where
    read deadline as limit
    blockTimeBefore(limit) as early
    when early write seen := open_
  end
end

noctium_contract Stored where
  cell label : OpaqueString
  cell seen : Bool
  entry mark uses flagInputs where
    write seen := open_
  end
end

noctium_contract Hashed where
  cell last : Bytes32
  entry part uses guardedInputs where
    when open_ write last := persistentHashNative(cast(Native, amount - account))
  end
  entry partAlways uses guardedInputs where
    write last := persistentHashNative(cast(Native, amount - account))
  end
  entry whole uses guardedInputs where
    when open_ write last := persistentHashNative(cast(Native, amount))
  end
  entry wholeAlways uses guardedInputs where
    write last := persistentHashNative(cast(Native, amount))
  end
end
