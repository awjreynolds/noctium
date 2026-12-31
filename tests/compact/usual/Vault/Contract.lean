import Noctium
open scoped Noctium

noctium_circuit depositInputs where
  /-- The account that is credited. Everyone sees it. -/
  public account : UInt 8
  /-- Whole tokens put in. Everyone sees it. -/
  public amount : UInt 16
end

noctium_circuit withdrawInputs where
  public account : UInt 8
  public amount : UInt 16
end

/-- A vault that holds a balance per account, with a limit on each deposit. -/
noctium_contract Vault where
  /-- The largest single deposit. -/
  cell limit : UInt 16
  /-- Sum of all balances. -/
  cell total : UInt 32
  /-- Tokens held for each account number. -/
  map balances : UInt 8 => UInt 16
  constructor(cap : UInt 16) where
    initialize limit := cap
    initialize total := 0
  end
  /-- Anyone may add up to the limit to any account. -/
  entry deposit uses depositInputs where
    read limit as cap
    read total as sum
    assert amount > 0, "empty deposit"
    assert amount <= cap, "deposit exceeds the limit"
    member balances[account] as known
    when known read balances[account] as old
    insert balances[account] := cast(UInt 16, add(old, amount))
    write total := cast(UInt 32, add(sum, amount))
  end
  /-- Anyone may take from an account up to its balance. -/
  entry withdraw uses withdrawInputs where
    read balances[account] as held
    read total as sum
    assert amount <= held, "insufficient balance"
    when amount <= held insert balances[account] := held - amount
    when amount <= held write total := sum - amount
  end
end
