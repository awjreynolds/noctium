import Noctium.Frontend

open scoped Noctium

noctium_require_source_api "0.1.0"
noctium_require_target "midnight-ledger-10-zkir-4.0.0-rc.2"

namespace LanguageExamples

noctium_circuit inspectInputs where
  public x : Native
  public y : Native
  public nonce : Bytes32
  output digest : Bytes32 := persistentHashNativeVector([x, y])
  output nextNonce : Bytes32 := shieldedOutputNonce(nonce)
end

noctium_circuit limits where
  public color : Bytes32
  public limit : UInt 128
  public cutoff : UInt 64
end

noctium_contract Window where
  entry inspect uses limits where
    tokenBalanceLt(color, true, limit) as below
    tokenBalanceGt(color, true, limit) as above
    blockTimeAfter(cutoff) as late
    blockTimeAtOrAfter(cutoff) as reached
    blockTimeAtOrBefore(cutoff) as timely
    return low : Bool := below
    return high : Bool := above
    return expired : Bool := late
    return started : Bool := reached
    return early : Bool := timely
  end
end

noctium_circuit keys where
  public owner : Native
  public group : Native
  public item : Native
  public active : Bool
end

noctium_contract Records where
  tree flags : Native => Native => Set struct Flag { enabled : Bool amount : UInt 16 }
  tree values : Native => Native => Native => struct Key { enabled : Bool amount : UInt 16 } => Native
  tree scores : struct ScoreKey { enabled : Bool amount : UInt 16 } => Native
  tree notes : struct NoteKey { enabled : Bool amount : UInt 16 } => struct Note { size : UInt 16 }
  list history : struct Change { enabled : Bool size : UInt 16 }
  constructor() where
    insert scores[fields(true, 1)] := 2
    insert notes[fields(true, 1)] := fields(2)
    pushFront history := fields(true, 2)
  end
  entry prepare uses keys where
    insertDefault values[owner][group][item][fields(active, 1)]
  end
end

noctium_contract InitialCount where
  counter total
  constructor(enabled : Bool) where
    let step := uint(1)
    if enabled then { increment total by step } else { increment total by 2 }
  end
  entry inspect uses keys where
    read total as count
    return result : UInt 64 := count
  end
end

noctium_circuit wideOutputs where
  public color : Bytes32
  let key : Bytes32 := shieldedBurnKey()
  let lead : UInt 8 := byteAt(key, 0)
  output pair : Bytes 64 := concatBytes(key, color)
  output first : Bytes 16 := sliceBytes(key, 0, 16)
  output rest : Bytes 16 := sliceBytes(key, 16, 32)
  output number : UInt 8 := lead
end

noctium_witness rangeObserve(index : Native) : Unit

noctium_witness_circuit rangeExample where
  for index in (1) ..< (3) do
    witness rangeObserve(index)
  end
end

/-- Checks one size. -/
noctium_circuit documentedInputs where
  /-- Everyone sees the size. -/
  public size : UInt 8
end

/-- Keeps no state. -/
noctium_contract DocumentedPing where
  /-- Anyone may call. -/
  entry ping uses documentedInputs where
  end
end

noctium_contract DocumentedLimit where
  /-- The largest accepted size. -/
  cell limit : UInt 8
  constructor(
      /-- The deployer chooses the limit. -/
      start : UInt 8) where
    /-- A limit of zero would refuse every call. -/
    assert start > 0, "zero limit"
    initialize limit := start
  end
  entry check uses documentedInputs where
    read limit as most
    /-- Keeps large sizes out. -/
    assert size <= most, "too large"
  end
end

private def billWire : Noctium.Helpers.Wire.Codec := {
  payload := .structure "Bill"
  frameBytes := 3
  composites := {structures := [{id := "Bill", fields := [
    {name := "amount", type := .scalar (.uint 65535)}, {name := "paid", type := .scalar .bool}]}]}
}

noctium_witness_circuit sealBill using billWire where
  private bill : Payload billWire
  private opening : Bytes32
  output digest : Bytes32 := disclose(persistentHash(bill))
  output commitment : Bytes32 := assumeFreshOpening(persistentCommit(bill, opening))
end

end LanguageExamples
