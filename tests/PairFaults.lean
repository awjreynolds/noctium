import Noctium.Frontend

section
open scoped Noctium

noctium_circuit payInputs where
  private sender : Bytes32
  private amount : UInt 32
end

noctium_contract Coins where
  map paid : Bytes32 => UInt 32
  entry pay uses payInputs arguments [sender, amount] where
    insert paid[disclose(sender)] := disclose(amount)
  end
  entry tryPay uses payInputs arguments [sender, amount] where
    when disclose(amount <= 100) insert paid[disclose(sender)] := disclose(amount)
    return done : Bool := disclose(amount <= 100)
  end
end

noctium_circuit wideInputs where
  public user : Bytes32
  public amount : UInt 64
  private opening : Native
end

noctium_circuit tillInputs where
  public target : Bytes32
  public user : Bytes32
  public amount : UInt 32
  public flag : Bool
  private opening : Native
end

noctium_contract Till where
  sealed cell coins : Bytes32
  map credits : Bytes32 => UInt 64
  cell mark : Native
  constructor(address : Bytes32) where
    initialize coins := address
    initialize mark := 0
  end
  entry exact uses wideInputs where
    read coins as target
    assert amount <= 4294967295, "limit"
    claimContractCall(target, disclose(callCommitment(Coins, "pay", opening, [user, cast(UInt 32, select(amount <= 4294967295, amount, uint(1)))], [])))
    insert credits[user] := amount
  end
  entry wide uses wideInputs where
    read coins as target
    claimContractCall(target, disclose(callCommitment(Coins, "pay", opening, [user, cast(UInt 32, select(amount <= 4294967295, amount, uint(1)))], [])))
    insert credits[user] := amount
  end
  entry hashed uses wideInputs where
    read coins as target
    assert amount <= 4294967295, "limit"
    write mark := poseidon2(17, cast(Native, amount), 1)
    claimContractCall(target, disclose(callCommitment(Coins, "pay", opening, [user, cast(UInt 32, select(amount <= 4294967295, amount, uint(1)))], [])))
  end
  entry chosen uses tillInputs where
    claimContractCall(target, disclose(callCommitment(Coins, "pay", opening, [user, amount], [])))
    insert credits[user] := cast(UInt 64, amount)
  end
  entry lax uses tillInputs where
    claimContractCall(target, disclose(callCommitment(Coins, "tryPay", opening, [user, amount], [flag])))
    insert credits[user] := cast(UInt 64, amount)
  end
  entry double uses tillInputs where
    claimContractCall(target, disclose(callCommitment(Coins, "pay", opening, [user, amount], [])))
    claimContractCall(target, disclose(callCommitment(Coins, "tryPay", opening, [user, amount], [flag])))
    insert credits[user] := cast(UInt 64, amount)
  end
  entry positive uses tillInputs where
    when amount > 0 claimContractCall(target, disclose(callCommitment(Coins, "pay", opening, [user, amount], [])))
    when amount > 0 insert credits[user] := cast(UInt 64, amount)
  end
  entry timed uses tillInputs where
    when flag blockTimeAtOrAfter(100) as due
    assert boolOr(boolNot(flag), due), "early"
    claimContractCall(target, disclose(callCommitment(Coins, "pay", opening, [user, amount], [])))
    insert credits[user] := cast(UInt 64, amount)
  end
end

end
