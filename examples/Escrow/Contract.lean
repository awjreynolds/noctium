import Noctium
open scoped Noctium

/-! The caller proves knowledge of a secret and never publishes it. -/
noctium_circuit settlement where
  private secret : Bytes32
end

/-! Holds 100 internal credits until one settlement. At most one release or refund succeeds.
Public: the three account hashes, the deadline, the amount and the credited account.
An accepted release does not publish whether the buyer or the arbiter called.
No token moves and no entry spends a credit. -/
noctium_contract Escrow where
  /- Hash of the secret that releases before the deadline and refunds from the deadline. Fixed. -/
  sealed cell buyer : Bytes32
  /- Account that a release credits. Its secret opens no entry. Fixed. -/
  sealed cell seller : Bytes32
  /- Hash of the secret that also releases before the deadline. It never refunds. Fixed. -/
  sealed cell arbiter : Bytes32
  /- First Unix second at which a release is refused and a refund is allowed. Fixed. -/
  sealed cell deadline : UInt 64
  /- 100 until the settlement, then 0 for ever. -/
  cell locked : UInt 8
  /- Empty until the settlement. Then exactly one account holds 100. -/
  map credits : Bytes32 => UInt 8
  /- Refuses two equal accounts, and a deadline that is no date in seconds. It cannot see the
  current time: a deadline in the past deploys and allows only a refund. -/
  constructor(b : Bytes32, s : Bytes32, a : Bytes32, d : UInt 64) where
    assert boolNot(eq(b, s)), "buyer is seller"
    assert boolNot(eq(b, a)), "buyer is arbiter"
    assert boolNot(eq(s, a)), "seller is arbiter"
    assert d > 1700000000, "deadline too early"
    assert d < 100000000000, "deadline too late"
    initialize deadline := d
    initialize buyer := b
    initialize seller := s
    initialize arbiter := a
    initialize locked := 100
  end
  /- Credits the seller with all locked credits. Refuses a second settlement, a block at or after
  the deadline, and any secret except those of the buyer and the arbiter. -/
  entry release uses settlement where
    read buyer as payer
    read seller as payee
    read arbiter as judge
    read locked as amount
    assert missing(credits[payee]), "already credited"
    assert amount > 0, "closed"
    read deadline as limit
    blockTimeBefore(limit) as early
    assert early, "release expired"
    assert boolOr(eq(persistentHash32(secret), payer), eq(persistentHash32(secret), judge)), "wrong releaser"
    insert credits[payee] := amount
    write locked := 0
  end
  /- Credits the buyer with all locked credits. Refuses a second settlement, a block before the
  deadline, and any secret except that of the buyer. -/
  entry refund uses settlement where
    read buyer as payer
    read locked as amount
    assert missing(credits[payer]), "already credited"
    assert amount > 0, "closed"
    read deadline as limit
    blockTimeAtOrAfter(limit) as due
    assert due, "refund too early"
    assert eq(persistentHash32(secret), payer), "wrong buyer"
    insert credits[payer] := amount
    write locked := 0
  end
end
