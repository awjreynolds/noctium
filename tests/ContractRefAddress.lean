import Noctium.Frontend
open scoped Noctium

noctium_interface Desk where
  entry price accepts [] yields [amount : Native]
end

noctium_circuit route where
  public desk : ContractRef Desk
  public color : Bytes32
end

/-- @ +3:45...50
error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs (positions := true) in
noctium_contract DirectReference where
  entry spend uses route where
    claimUnshieldedCoinSpend(color, 5, true, false, desk)
  end
end

/-- @ +6:45...50
error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs (positions := true) in
noctium_contract StoredReference where
  cell target : ContractRef Desk
  entry spend uses route where
    read target as stored
    let alias := disclose(stored)
    claimUnshieldedCoinSpend(color, 5, true, false, alias)
  end
end

noctium_contract ContractRecipient where
  entry spend uses route where
    claimUnshieldedCoinSpend(color, 5, true, true, desk)
  end
end
