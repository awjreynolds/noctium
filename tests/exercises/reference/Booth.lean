import Terms
open scoped Noctium

noctium_circuit sellInputs where
  private opening : Native
  private count : UInt 32
end

noctium_contract Booth where
  cell quota : Bytes32
  cell sold : UInt 32
  constructor(quota : Bytes32) where initialize quota := quota end
  entry sell uses sellInputs where
    read quota as target
    claimContractCall(target,
      disclose(callCommitment(QuotaShape, QuotaCall, "take", opening, [count], [])))
    read sold as previous
    write sold := disclose(cast(UInt 32, add(previous, count)))
  end
end
