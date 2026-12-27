import Noctium.Frontend

/-! A contract for `proofs/EffectCalls.lean` whose map keys, map values, set members and cells
are records. No entrypoint writes `reserve`, whose layout is a shielded coin. -/

open scoped Noctium

noctium_circuit filing where
  public owner : Bytes32
  public active : Bool
  private amount : UInt 16
  public keep : Bool
end

noctium_circuit pricing where
  public owner : Bytes32
  public active : Bool
  public amount : UInt 16
  public price : UInt 16
end

noctium_contract EffectCallRecords where
  tree receipts : struct Memo {
    active : Bool
    amount : UInt 16
  } => struct Receipt {
    owner : Bytes32
    kept : Bool
  }

  tree prices : Bytes32 => struct Memo {
    active : Bool
    amount : UInt 16
  } => UInt 16

  set seen : struct Memo {
    active : Bool
    amount : UInt 16
  }

  tree archive : Bytes32 => Native => struct Receipt {
    owner : Bytes32
    kept : Bool
  }

  cell latest : struct Memo {
    active : Bool
    amount : UInt 16
  }

  cell reserve : struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }

  entry file uses filing where
    insert receipts[fields(active, disclose(amount))] := fields(owner, keep)
    when keep insert seen[fields(active, disclose(amount))]
    member seen[fields(active, disclose(amount))] as marked
    return present : Bool := marked
  end

  entry reprice uses pricing where
    member prices[owner][fields(active, amount)] as known
    assert known, "known must hold"
    read prices[owner][fields(active, amount)] as before
    insert prices[owner][fields(active, amount)] := price
    return previous : UInt 16 := before
  end

  entry withdraw uses filing where
    remove prices[owner][fields(active, disclose(amount))]
    when keep remove seen[fields(active, disclose(amount))]
  end

  entry store uses filing where
    insert archive[owner][7] := fields(owner, active)
    write latest := fields(active, disclose(amount))
  end
end
