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
  entry named uses route where
    let alias := disclose(desk)
    claimUnshieldedCoinSpend(color, 5, true, true, alias)
  end
end

noctium_interface Directory where
  entry lookup accepts [] yields [target : ContractRef Desk]
end

noctium_circuit payment where
  private offered : OfferedCoin
  public desk : ContractRef Desk
  public directory : ContractRef Directory
end

/-- @ +4:41...45
error: this value already has an address type. Give it as the recipient -/
#guard_msgs (positions := true) in
noctium_contract UserTag where
  entry pay uses payment where
    receiveCoin(disclose(offered), anyColor) as coin
    sendCoin(coin, contractOrUser(false, desk), coin_value) as (sent, change)
    discard change
  end
end

/-- @ +5:41...46
error: this value already has an address type. Give it as the recipient -/
#guard_msgs (positions := true) in
noctium_contract NamedUserTag where
  entry pay uses payment where
    let alias := disclose(desk)
    receiveCoin(disclose(offered), anyColor) as coin
    sendCoin(coin, contractOrUser(false, alias), coin_value) as (sent, change)
    discard change
  end
end

/-- @ +4:53...58
error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs (positions := true) in
noctium_contract LookupRecipient where
  entry pay uses payment where
    let answer := call directory.lookup()
    claimUnshieldedCoinSpend(nativeToken(), 5, true, false, answer)
  end
end

/-- @ +5:35...41
error: the caller chooses this color, so every color passes. Name a constant, a color from the state or a token of this contract, or write anyColor -/
#guard_msgs (positions := true) in
noctium_contract CallerColor where
  entry pay uses payment where
    let answer := call directory.lookup()
    let chosen := disclose(answer)
    receiveCoin(disclose(offered), chosen) as coin
    discard coin
  end
end

noctium_contract ContractPayments where
  entry direct uses payment where
    receiveCoin(disclose(offered), anyColor) as coin
    sendCoin(coin, desk, coin_value) as (sent, change)
    discard change
  end
  entry taggedAddress uses payment where
    readCaller as (present, isContract, caller, user)
    assert present, "caller required"
    assert isContract, "contract required"
    receiveCoin(disclose(offered), anyColor) as coin
    sendCoin(coin, contractOrUser(true, caller), coin_value) as (sent, change)
    discard change
  end
  entry taggedInput uses payment where
    receiveCoin(disclose(offered), anyColor) as coin
    sendCoin(coin, contractOrUser(true, desk), coin_value) as (sent, change)
    discard change
  end
  entry tagged uses payment where
    let alias := disclose(desk)
    receiveCoin(disclose(offered), anyColor) as coin
    sendCoin(coin, contractOrUser(true, alias), coin_value) as (sent, change)
    discard change
  end
  entry lookup uses payment where
    let answer := call directory.lookup()
    claimUnshieldedCoinSpendTo(nativeToken(), 5, true, publicAddressContract(disclose(answer)))
  end
end

/-- @ +3:65...69
error: PublicAddress.user expects UserAddress, got ContractAddress -/
#guard_msgs (positions := true) in
noctium_contract UserPayment where
  entry spend uses route where
    claimUnshieldedCoinSpendTo(color, 5, true, publicAddressUser(desk))
  end
end
