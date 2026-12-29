import Noctium.Frontend

/-! A second contract for `proofs/EffectCalls.lean`. Its entrypoints use ledger effects that
`tests/EffectCallCases.lean` leaves out. -/

open scoped Noctium

noctium_circuit counterChange where
  public limit : UInt 64
  private amount : UInt 16
  public refund : Bool
end

noctium_circuit ballot where
  public active : Bool
  public support : Bool
  public round : UInt 16
  private weight : UInt 16
end

noctium_contract EffectCallLedger where
  counter total
  cell chair : Bytes32
  map votes : Bool => UInt 8

  constructor(chair : Bytes32) where initialize chair := chair end

  entry spend uses counterChange where
    counterLessThan total against limit as isBelow
    assert isBelow, "isBelow must hold"
    increment total by disclose(amount)
    when refund decrement total by 2
    read total as spent
    return result : UInt 64 := spent
  end

  entry vote uses ballot where
    when active read chair as holder
    when active assert eq(round, uint(3)), "check failed: eq(round, uint(3))"
    when active insert votes[support] := cast(UInt 8, disclose(weight))
    return previous : Bytes32 := holder
  end

  entry enroll uses ballot where
    read total as observed
    assert missing(votes[support]), "votes already contains this key"
    insert votes[support] := 1
    remove votes[active]
    assert missing(votes[active]), "votes already contains this key"
    return count : UInt 64 := observed
  end
end
