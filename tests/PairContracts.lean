import Noctium.Frontend

section
open scoped Noctium

noctium_circuit moveFunds where
  private secret : Bytes32
  private sender : Bytes32
  private receiver : Bytes32
  private amount : UInt 32
end

noctium_contract Token where
  map balances : Bytes32 => UInt 32
  constructor(founder : Bytes32) where
    insert balances[founder] := 100
  end
  entry transfer uses moveFunds arguments [sender, receiver, amount] where
    assert eq(persistentHash32(secret), sender), "wrong sender"
    assert amount > 0, "zero"
    assert boolNot(eq(sender, receiver)), "same"
    member balances[disclose(sender)] as funded
    when funded read balances[disclose(sender)] as held
    assert amount <= held, "balance"
    member balances[disclose(receiver)] as listed
    when listed read balances[disclose(receiver)] as into
    when disclose(amount <= held) insert balances[disclose(sender)] := disclose(sub(held, amount))
    insert balances[disclose(receiver)] := disclose(cast(UInt 32, add(into, amount)))
  end
end

noctium_circuit request where
  private secret : Bytes32
  private opening : Native
  public user : Bytes32
  public amount : UInt 32
end

noctium_circuit probeRequest where
  public target : Bytes32
  public selector : Bytes32
  public twice : Bool
  public cutoff : UInt 64
  public user : Bytes32
  public amount : UInt 32
  private opening : Native
end

noctium_contract Vault where
  sealed cell tokenAddress : Bytes32
  sealed cell custody : Bytes32
  map credits : Bytes32 => UInt 32
  constructor(target : Bytes32, keeper : Bytes32) where
    initialize tokenAddress := target
    initialize custody := keeper
  end
  entry deposit uses request where
    read tokenAddress as target
    read custody as keeper
    assert eq(persistentHash32(secret), user), "wrong user"
    assert boolNot(eq(user, keeper)), "same"
    assert amount > 0, "zero"
    member credits[user] as known
    when known read credits[user] as old
    assert add(old, amount) <= 4294967295, "overflow"
    claimContractCall(target, disclose(callCommitment(Token, "transfer", opening, [user, keeper, amount], [])))
    when add(old, amount) <= 4294967295 insert credits[user] := cast(UInt 32, add(old, amount))
  end
  entry probe uses probeRequest where
    read custody as keeper
    read credits[user] as old
    blockTimeAtOrAfter(cutoff) as started
    assert started, "early"
    claimContractCall(target, selector, disclose(callCommitment(Token, "transfer", opening, [user, keeper, amount], [])))
    when twice claimContractCall(target, selector, disclose(callCommitment(Token, "transfer", opening, [user, keeper, amount], [])))
    when add(old, amount) <= 4294967295 insert credits[user] := cast(UInt 32, add(old, amount))
  end
  entry silent uses request where
    read tokenAddress as target
    read custody as keeper
    assert eq(persistentHash32(secret), user), "wrong user"
    when amount <= 50 claimContractCall(target, disclose(callCommitment(Token, "transfer", opening, [user, keeper, amount], [])))
    insert credits[user] := amount
  end
  entry generous uses request where
    read tokenAddress as target
    read custody as keeper
    assert eq(persistentHash32(secret), user), "wrong user"
    assert amount <= 1000, "limit"
    claimContractCall(target, disclose(callCommitment(Token, "transfer", opening, [user, keeper, amount], [])))
    insert credits[user] := cast(UInt 32, add(amount, uint(40)))
  end
  entry withdraw uses request where
    read tokenAddress as target
    read custody as keeper
    assert eq(persistentHash32(secret), user), "wrong user"
    assert boolNot(eq(user, keeper)), "same"
    assert amount > 0, "zero"
    member credits[user] as known
    when known read credits[user] as old
    assert amount <= old, "excess"
    claimContractCall(target, disclose(callCommitment(Token, "transfer", opening, [keeper, user, amount], [])))
    when amount <= old insert credits[user] := sub(old, amount)
  end
end

end
