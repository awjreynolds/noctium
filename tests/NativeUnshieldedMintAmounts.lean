import Noctium.Frontend

open scoped Noctium

noctium_circuit unshieldedMintAmountInputs where
  public domain : Bytes32
  public amount : UInt 64
  public isContract : Bool
  public recipient : Bytes32
  public enabled : Bool
end

noctium_contract NativeUnshieldedMintAmounts where
  entry mint uses unshieldedMintAmountInputs where
    when enabled mintUnshieldedTo(domain, amount, isContract, recipient) as mintedColor
    return color : Bytes32 := disclose(mintedColor)
  end
end
