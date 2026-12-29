import Noctium
open scoped Noctium

noctium_circuit moveFunds where
  private secret : Bytes32
  private sender : Bytes32
  private receiver : Bytes32
  private amount : UInt 32
end

noctium_contract Token where
  map balances : Bytes32 => UInt 32
  constructor(founder : Bytes32, supply : UInt 32) where
    insert balances[founder] := supply
  end
  entry transfer uses moveFunds arguments [sender, receiver, amount] where
    assert eq(persistentHash32(secret), sender), "wrong sender"
    assert amount > 0, "zero"
    assert boolNot(eq(sender, receiver)), "same account"
    member balances[disclose(sender)] as funded
    when funded read balances[disclose(sender)] as held
    assert amount <= held, "balance"
    member balances[disclose(receiver)] as listed
    when listed read balances[disclose(receiver)] as into
    assert add(into, amount) <= 4294967295, "overflow"
    when disclose(amount <= held) insert balances[disclose(sender)] := disclose(sub(held, amount))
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
  sealed cell custody : Bytes32
  map credits : Bytes32 => UInt 32
  constructor(token : Bytes32, keeper : Bytes32) where
    initialize tokenAddress := token
    initialize custody := keeper
  end
  entry deposit uses request where
    read tokenAddress as token
    read custody as keeper
    assert eq(persistentHash32(secret), user), "wrong user"
    member credits[user] as known
    when known read credits[user] as old
    assert add(old, amount) <= 4294967295, "overflow"
    claimContractCall(token, disclose(callCommitment(Token, "transfer", opening, [user, keeper, amount], [])))
    when add(old, amount) <= 4294967295 insert credits[user] := cast(UInt 32, add(old, amount))
  end
end
