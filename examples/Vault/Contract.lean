import Noctium
open scoped Noctium

/-! Keeps a balance for each account number, with a limit on each deposit.

Who may call: anyone may add to every account and take from every account. The contract shows the
checks and the arithmetic of a balance. It does not check who owns an account.

What an observer learns: everything. The account, the amount, the limit and every balance are public.

What can go wrong: no token moves. An account holds at most 65535, and a deposit above that is
refused before the circuit, without a text of its own. -/

noctium_circuit depositInputs where
  /-- The account that is credited. -/
  public account : UInt 8
  /-- Whole tokens put in. -/
  public amount : UInt 16
end

noctium_circuit withdrawInputs where
  /-- The account that is debited. -/
  public account : UInt 8
  /-- Whole tokens taken out. -/
  public amount : UInt 16
end

/-- A balance for each account number and the sum of all balances. No token moves. -/
noctium_contract Vault where
  /-- The largest single deposit. Fixed by the constructor. -/
  cell limit : UInt 16
  /-- The sum of all balances. -/
  cell total : UInt 32
  /-- The balance of each account number that received a deposit. -/
  map balances : UInt 8 => UInt 16
  /-- Sets the limit and starts without balances. -/
  constructor(cap : UInt 16) where
    initialize limit := cap
    initialize total := 0
  end
  /-- Anyone may add an amount up to the limit to an account. Refuses an empty deposit. -/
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
  /-- Anyone may take from an account up to its whole balance. The one check covers both
  subtractions below it. -/
  entry withdraw uses withdrawInputs where
    read balances[account] as held
    read total as sum
    assert amount <= held, "insufficient balance"
    insert balances[account] := held - amount
    write total := sum - amount
  end
end
