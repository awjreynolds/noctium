import Noctium.Frontend

open scoped Noctium

noctium_circuit spendEventInputs where
  public active : Bool
  public isUser : Bool
  public userKey : Bytes 32
  public contractAddress : Bytes 32
  public domain : Bytes 32
  public token : Bytes 32
  public amount : UInt 128
end

noctium_contract GuardedSpendEvent where
  entry logGuardedSpend uses spendEventInputs where
    when active emitEvent(UnshieldedSpend,
      isUser := isUser, userKey := userKey, contractAddress := contractAddress,
      domainSep := domain, tokenType := token, amount := amount)
  end
end

/-- error: unknown field 'domainSep' for event 'UnshieldedBurn' -/
#guard_msgs in
noctium_contract InvalidBurnEvent where
  entry invalid uses spendEventInputs where
    emitEvent(UnshieldedBurn,
      isUser := isUser, userKey := userKey, contractAddress := contractAddress,
      domainSep := domain, tokenType := token, amount := amount)
  end
end
