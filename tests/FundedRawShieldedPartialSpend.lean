import Noctium.Frontend

open scoped Noctium

noctium_circuit rawPartialTipInputs where
  public domain : Bytes32
  private nonce : Bytes32
  private color : Bytes32
end

noctium_circuit rawPartialSpendInputs where
  private nonce : Bytes32
  private sendAmount : UInt 128
  private recipient : Bytes32
  private inputNullifier : Bytes32
  private userCommitment : Bytes32
  private changeCommitment : Bytes32
end

noctium_circuit rawPartialProbeInputs where
  private inputNullifier : Bytes32
  private userCommitment : Bytes32
  private changeCommitment : Bytes32
  public enabled : Bool
end

noctium_contract FundedRawShieldedPartialSpend where
  tree pot : Bytes32 => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }

  entry tip uses rawPartialTipInputs where
    mintShielded(domain, 5)
    receiveShieldedToMap(pot, disclose(nonce), disclose(color), 5)
  end

  entry spendRawPartial uses rawPartialSpendInputs where
    claimShielded(nullifier, disclose(inputNullifier))
    claimShielded(spend, disclose(userCommitment))
    claimShielded(spend, disclose(userCommitment))
    claimShielded(spend, disclose(changeCommitment))
    claimShielded(receive, disclose(changeCommitment))
    sendShieldedFromMap(pot, disclose(nonce), disclose(sendAmount), disclose(recipient))
  end

  entry probeRaw uses rawPartialProbeInputs where
    when enabled claimShielded(nullifier, disclose(inputNullifier))
    when enabled claimShielded(spend, disclose(userCommitment))
    when enabled claimShielded(spend, disclose(userCommitment))
    when enabled claimShielded(spend, disclose(changeCommitment))
    when enabled claimShielded(receive, disclose(changeCommitment))
  end
end
