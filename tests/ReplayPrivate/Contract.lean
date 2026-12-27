import Noctium.Frontend
open scoped Noctium

noctium_private_state Wallet where
  cell saved : UInt 8
end

noctium_witness nextValue(previous : UInt 8) : UInt 8

noctium_witness_circuit advance where
  public expected : UInt 8
  public commitUpdate : Bool
  read private Wallet.saved as previous
  let next : UInt 8 := witness nextValue(previous)
  assert eq(next, cast(UInt 8, add(previous, uint(1)))), "private counter must increase by one"
  assert eq(next, expected), "next does not match expected"
  stage Wallet.saved := next
  output nextCount : UInt 8 := expected
end

noctium_contract PrivateStateCounter where
  cell count : UInt 8
  entry advance uses advance where
    read count as current
    assert commitUpdate, "cancelled"
    assert eq(add(current, uint(1)), expected), "counter does not match expected increment"
    write count := nextCount
  end
end
