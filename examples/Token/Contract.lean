import Noctium.Frontend
open scoped Noctium

noctium_circuit debitInputs where
  public account : Native
  public amount : UInt 32
end

noctium_contract Token where
  map balances : Native => UInt 32
  constructor(owner : Native, supply : UInt 32) where
    insert balances[disclose(owner)] := disclose(supply)
  end
  entry debit uses debitInputs where
    member balances[account] as known
    assert known, "unknown account"
    when known read balances[account] as available
    assert amount <= available, "insufficient balance"
    when amount <= available insert balances[account] := cast(UInt 32, sub(available, amount))
  end
end
