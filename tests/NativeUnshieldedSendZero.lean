import Noctium.Frontend

open scoped Noctium

noctium_circuit unshieldedSendZeroInputs where
  public active : Bool
  public color : Bytes32
  public amount : UInt 128
  public recipient : Bytes32
end

noctium_contract NativeUnshieldedSendZero where
  entry send uses unshieldedSendZeroInputs where
    when active incUnshieldedOutputs(color, amount, true)
    when active claimUnshieldedCoinSpend(color, amount, true, true, recipient)
    readSelf as own
    when boolAnd(active, eq(recipient, own)) incUnshieldedInputs(color, amount, true)
  end
end
