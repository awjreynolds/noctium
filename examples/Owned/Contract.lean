import Noctium.Frontend
open scoped Noctium

noctium_circuit mintInputs where
  private secret : Bytes32
  public to : Bytes32
  public amount : UInt 32
end

noctium_circuit transferInputs where
  private secret : Bytes32
  public sender : Bytes32
  public receiver : Bytes32
  public amount : UInt 32
end

noctium_contract Mine where
  sealed cell owner : Bytes32
  cell supply : UInt 32
  map balances : Bytes32 => UInt 32
  constructor(ownerHash : Bytes32) where
    initialize owner := ownerHash
    initialize supply := 0
  end
  entry mint uses mintInputs where
    read owner as expected
    read supply as before
    assert eq(persistentHash32(secret), expected), "not the owner"
    assert add(before, amount) <= 4294967295, "supply overflow"
    member balances[to] as known
    when known read balances[to] as old
    when add(before, amount) <= 4294967295 insert balances[to] := cast(UInt 32, add(old, amount))
    when add(before, amount) <= 4294967295 write supply := cast(UInt 32, add(before, amount))
  end
  entry transfer uses transferInputs where
    assert eq(persistentHash32(secret), sender), "wrong spender"
    assert boolNot(eq(sender, receiver)), "same account"
    read balances[sender] as held
    assert amount <= held, "insufficient balance"
    member balances[receiver] as listed
    when listed read balances[receiver] as into
    when amount <= held insert balances[sender] := sub(held, amount)
    insert balances[receiver] := cast(UInt 32, add(into, amount))
  end
end
