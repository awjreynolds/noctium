import Noctium.Frontend

/-! A contract for `proofs/EffectCalls.lean` whose entrypoints read whole records from cells, maps
and lists. No entrypoint writes `reserve`, whose layout is a shielded coin. -/

open scoped Noctium

noctium_circuit reading where
  public owner : Bytes32
  public active : Bool
  private amount : UInt 16
end

noctium_contract EffectCallReads where
  cell latest : struct Receipt {
    owner : Bytes32
    kept : Bool
  }

  tree receipts : Bytes32 => struct Receipt {
    owner : Bytes32
    kept : Bool
  }

  tree archive : struct Memo {
    active : Bool
    amount : UInt 16
  } => struct Receipt {
    owner : Bytes32
    kept : Bool
  }

  list history : struct Memo {
    active : Bool
    amount : UInt 16
  }

  tree queues : Bytes32 => List struct Memo {
    active : Bool
    amount : UInt 16
  }

  cell reserve : struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }

  map audited : Bytes32 => Bool

  constructor(owner : Bytes32, kept : Bool, nonce : Bytes32, color : Bytes32,
      value : UInt 128, mtIndex : UInt 64) where
    initialize latest := fields(owner, kept)
    initialize reserve := fields(nonce, color, value, mtIndex)
  end

  entry review uses reading where
    read latest as last
    when active read receipts[owner] as mine
    return lastKept : Bool := last_kept
    return mineKept : Bool := mine_kept
    return mineOwner : Bytes32 := mine_owner
  end

  entry search uses reading where
    read archive[fields(active, disclose(amount))] as found
    insert receipts[owner] := fields(found_owner, found_kept)
    return kept : Bool := found_kept
  end

  entry peek uses reading where
    head history as first
    when active head queues[owner] as next
    when first_active popFront history
    return front : UInt 16 := first_amount
    return queued : UInt 16 := next_amount
  end

  entry audit uses reading where
    read reserve as coin
    assert missing(audited[owner]), "audited already contains this key"
    insert audited[owner] := active
    return value : UInt 128 := coin_value
  end
end
