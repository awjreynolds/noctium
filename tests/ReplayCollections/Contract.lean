import Noctium.Frontend
open scoped Noctium

noctium_circuit depositInputs where
  public account : Native
  public amount : UInt 32
  private ticket : Native
  assert eq(ticket, 73), "invalid ticket"
end

noctium_contract Vault where
  cell limit : UInt 32
  map balances : Native => UInt 32
  set seen : Native
  counter deposits
  list amounts : UInt 32
  tree history : Native => UInt 32 => Bool
  cell last : struct Deposit {
    account : Native
    amount : UInt 32
  }
  constructor(maximum : UInt 32) where
    initialize limit := maximum
    initialize last := fields(0, 0)
  end
  entry deposit uses depositInputs where
    read limit as maximum
    assert amount <= maximum, "deposit exceeds limit"
    member balances[account] as known
    when known read balances[account] as previous
    insert balances[account] := cast(UInt 32, add(previous, amount))
    insert seen[account]
    increment deposits by 1
    pushFront amounts := amount
    if eq(known, false) then {
      insert history[account] := emptyMap
    } else {
    }
    insert history[account][amount] := true
    write last := fields(account, amount)
  end
end
