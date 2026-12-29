import Noctium
open scoped Noctium

noctium_circuit approval where
  private secret : Bytes32
  public owner : Bytes32
  public spender : Bytes32
  public amount : UInt 32
end

noctium_circuit movement where
  private holder : Bytes32
  private receiver : Bytes32
  private amount : UInt 32
end

noctium_contract Token where
  map balances : Bytes32 => UInt 32
  tree limits : Bytes32 => Bytes32 => UInt 32
  constructor(founder : Bytes32, supply : UInt 32) where
    insert balances[founder] := supply
  end
  entry approve uses approval where
    assert eq(persistentHash32(secret), owner), "wrong owner"
    member limits[owner] as known
    when boolNot(known) insertDefault limits[owner]
    insert limits[owner][spender] := amount
  end
  entry transferFrom uses movement arguments [holder, receiver, amount] where
    requireContractCaller(disclose(receiver))
    member limits[disclose(holder)] as known
    when known member limits[disclose(holder)][disclose(receiver)] as listed
    when listed read limits[disclose(holder)][disclose(receiver)] as allowed
    assert amount <= allowed, "allowance"
    member balances[disclose(holder)] as funded
    when funded read balances[disclose(holder)] as held
    member balances[disclose(receiver)] as listing
    when listing read balances[disclose(receiver)] as into
    assert boolNot(eq(holder, receiver)), "same account"
    assert amount <= held, "balance"
    assert add(into, amount) <= 4294967295, "overflow"
    if disclose(boolAnd(listed, amount <= allowed)) then {
      insert limits[disclose(holder)][disclose(receiver)] := disclose(sub(allowed, amount))
    } else {
    }
    when disclose(amount <= held) insert balances[disclose(holder)] := disclose(sub(held, amount))
    when disclose(add(into, amount) <= 4294967295) insert balances[disclose(receiver)] := disclose(cast(UInt 32, add(into, amount)))
  end
  entry transfer uses movement arguments [holder, receiver, amount] where
    requireContractCaller(disclose(holder))
    member balances[disclose(holder)] as funded
    when funded read balances[disclose(holder)] as held
    member balances[disclose(receiver)] as listing
    when listing read balances[disclose(receiver)] as into
    assert boolNot(eq(holder, receiver)), "same account"
    assert amount <= held, "balance"
    assert add(into, amount) <= 4294967295, "overflow"
    when disclose(amount <= held) insert balances[disclose(holder)] := disclose(sub(held, amount))
    when disclose(add(into, amount) <= 4294967295) insert balances[disclose(receiver)] := disclose(cast(UInt 32, add(into, amount)))
  end
end

noctium_circuit request where
  private secret : Bytes32
  private opening : Native
  public user : Bytes32
  public amount : UInt 32
end

noctium_contract Vault where
  sealed cell tokenAddress : Bytes32
  map credits : Bytes32 => UInt 32
  constructor(token : Bytes32) where
    initialize tokenAddress := token
  end
  entry deposit uses request where
    read tokenAddress as token
    readSelf as vault
    assert eq(persistentHash32(secret), user), "wrong user"
    member credits[user] as known
    when known read credits[user] as old
    assert add(old, amount) <= 4294967295, "overflow"
    claimContractCall(token, disclose(callCommitment(Token, "transferFrom", opening, [user, vault, amount], [])))
    when add(old, amount) <= 4294967295 insert credits[user] := cast(UInt 32, add(old, amount))
  end
  entry withdraw uses request where
    read tokenAddress as token
    readSelf as vault
    assert eq(persistentHash32(secret), user), "wrong user"
    member credits[user] as known
    when known read credits[user] as old
    assert amount <= old, "credit"
    claimContractCall(token, disclose(callCommitment(Token, "transfer", opening, [vault, user, amount], [])))
    when amount <= old insert credits[user] := sub(old, amount)
  end
end
