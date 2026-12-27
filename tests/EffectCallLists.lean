import Noctium.Frontend

/-! A contract for `proofs/EffectCalls.lean` with a list of records and a map of lists. -/

open scoped Noctium

noctium_circuit queueing where
  public owner : Bytes32
  public active : Bool
  private amount : UInt 16
end

noctium_contract EffectCallLists where
  list history : struct Step {
    active : Bool
    amount : UInt 16
  }

  tree queues : Bytes32 => List UInt 8

  entry append uses queueing where
    pushFront history := fields(active, disclose(amount))
    when active pushFront queues[owner] := cast(UInt 8, disclose(amount))
    length history as stored
    return count : UInt 64 := stored
  end

  entry take uses queueing where
    popFront queues[owner]
    when active popFront history
    length queues[owner] as remaining
    return count : UInt 64 := remaining
  end

  entry clear uses queueing where
    reset queues[owner]
    when active reset history
  end
end
