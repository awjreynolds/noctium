import Noctium.Frontend

open scoped Noctium

noctium_circuit rawMergeMintInputs where
  public domain : Bytes32
  private nonce : Bytes32
  private color : Bytes32
  private amount : UInt 64
end

noctium_circuit rawMergeInputs where
  private nonceA : Bytes32
  private nonceB : Bytes32
  private nullifierA : Bytes32
  private nullifierB : Bytes32
end

noctium_circuit rawMergeProbeInputs where
  private nullifierA : Bytes32
  private nullifierB : Bytes32
  public enabled : Bool
end

noctium_contract FundedRawShieldedMerge where
  tree pot : Bytes32 => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }

  entry mint uses rawMergeMintInputs where
    mintShielded(domain, disclose(amount))
    receiveShieldedToMap(pot, disclose(nonce), disclose(color), disclose(amount))
  end

  entry mergeRaw uses rawMergeInputs where
    claimShielded(nullifier, disclose(nullifierA))
    claimShielded(nullifier, disclose(nullifierA))
    claimShielded(nullifier, disclose(nullifierB))
    mergeShieldedFromMap(pot, disclose(nonceA), disclose(nonceB))
  end

  entry probeRaw uses rawMergeProbeInputs where
    when enabled claimShielded(nullifier, disclose(nullifierA))
    when enabled claimShielded(nullifier, disclose(nullifierA))
    when enabled claimShielded(nullifier, disclose(nullifierB))
  end
end
