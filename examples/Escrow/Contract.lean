import Noctium
open scoped Noctium

noctium_circuit settlement where
  private secret : Bytes32
end

noctium_contract Escrow where
  sealed cell buyer : Bytes32
  sealed cell seller : Bytes32
  sealed cell arbiter : Bytes32
  cell locked : UInt 8
  map credits : Bytes32 => UInt 8
  constructor(b : Bytes32, s : Bytes32, a : Bytes32) where
    assert boolNot(eq(b, s)), "buyer is seller"
    assert boolNot(eq(b, a)), "buyer is arbiter"
    assert boolNot(eq(s, a)), "seller is arbiter"
    initialize buyer := b
    initialize seller := s
    initialize arbiter := a
    initialize locked := 100
  end
  entry release uses settlement where
    read buyer as payer
    read seller as payee
    read arbiter as judge
    read locked as amount
    assert amount > 0, "closed"
    blockTimeBefore(100) as early
    assert early, "release expired"
    assert boolOr(eq(persistentHash32(secret), payer), eq(persistentHash32(secret), judge)), "wrong releaser"
    insert credits[payee] := amount
    write locked := 0
  end
  entry refund uses settlement where
    read buyer as payer
    read locked as amount
    assert amount > 0, "closed"
    blockTimeAtOrAfter(100) as due
    assert due, "refund too early"
    assert eq(persistentHash32(secret), payer), "wrong buyer"
    insert credits[payer] := amount
    write locked := 0
  end
end
