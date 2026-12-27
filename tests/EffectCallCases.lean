import Noctium.Frontend

/-! A small contract for the whole-call proofs in `proofs/EffectCalls.lean`: a Bytes32 cell
behind an assertion, a scalar map and a nested map. `raiseLimit` writes under a conjunction.
The key and the value that `moveLimit` writes under a condition can both fail. -/

open scoped Noctium

noctium_circuit ownerChange where
  public caller : Bytes32
  private next : Bytes32
end

noctium_circuit entryLookup where
  public group : Bytes32
  public account : Native
  public update : Bool
end

noctium_circuit limitChange where
  public account : Native
  public amount : UInt 64
  public approved : Bool
  public urgent : Bool
end

noctium_circuit limitMove where
  public amount : UInt 64
  public fee : UInt 64
  public charged : Bool
end

noctium_contract EffectCallCases where
  cell owner : Bytes32
  map limits : Native => UInt 64
  tree shares : Bytes32 => Native => UInt 64

  entry transferOwner uses ownerChange where
    read owner as current
    assert eq(caller, current), "caller does not match current"
    write owner := disclose(next)
    emitEvent(ShieldedSpend, nullifier := current)
    return previous : Bytes32 := current
  end

  entry copyShare uses entryLookup where
    member shares[group] as known
    assert known, "known must hold"
    member shares[group][account] as present
    read shares[group][account] as share
    when update insert limits[account] := share
    size shares[group] as members
    return hasShare : Bool := present
    return held : UInt 64 := share
    return memberCount : UInt 64 := members
  end

  entry raiseLimit uses limitChange where
    when boolAnd(approved, urgent) insert limits[account] := amount
    return raised : Bool := boolAnd(approved, urgent)
  end

  entry moveLimit uses limitMove where
    when charged insert limits[cast(Native, sub(amount, fee))] := cast(UInt 64, add(amount, fee))
    return moved : Bool := charged
  end
end
