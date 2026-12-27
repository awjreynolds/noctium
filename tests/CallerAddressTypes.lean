import Noctium.Frontend

/-! The two addresses that `readCaller` binds are a contract address and a user address. Neither
can take the place of the other. Compact 0.38.0 refuses the same programs. -/

open scoped Noctium

noctium_circuit callerAddressInputs where
  public enabled : Bool
  public color : Bytes32
end

noctium_contract CallerAddressTypes where
  cell total : Native

  entry always uses callerAddressInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, true, contractId)
    claimUnshieldedCoinSpend(color, 5, true, false, userId)
  end
  entry conditional uses callerAddressInputs where
    when enabled readCaller as (present, isContract, contractId, userId)
    when enabled claimUnshieldedCoinSpend(color, 5, true, true, contractId)
    when enabled claimUnshieldedCoinSpend(color, 5, true, false, disclose(userId))
  end
end

#guard (CallerAddressTypes.validate Noctium.Capabilities.source).isOk

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract ContractAsUser where
  cell total : Native
  entry spend uses callerAddressInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, false, contractId)
  end
end

/-- error: claimUnshieldedCoinSpend tag must be false for UserAddress -/
#guard_msgs in
noctium_contract UserAsContract where
  cell total : Native
  entry spend uses callerAddressInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, true, userId)
  end
end

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract ConditionalContractAsUser where
  cell total : Native
  entry spend uses callerAddressInputs where
    when enabled readCaller as (present, isContract, contractId, userId)
    when enabled claimUnshieldedCoinSpend(color, 5, true, false, contractId)
  end
end

/-- error: claimUnshieldedCoinSpend tag must be false for UserAddress -/
#guard_msgs in
noctium_contract ConditionalUserAsContract where
  cell total : Native
  entry spend uses callerAddressInputs where
    when enabled readCaller as (present, isContract, contractId, userId)
    when enabled claimUnshieldedCoinSpend(color, 5, true, true, userId)
  end
end
