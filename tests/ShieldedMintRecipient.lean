import Noctium.Frontend

open scoped Noctium

noctium_circuit shieldedMintRecipientInputs where
  public domain : Bytes32
  private nonce : Bytes32
  public value : UInt 64
  public isContract : Bool
  public recipient : Bytes32
end

noctium_contract ShieldedMintRecipient where
  entry mint uses shieldedMintRecipientInputs where
    readSelf as own
    mintShielded(domain, value)
    claimShielded(spend, disclose(sha256(concatBytes(
      bytes(21, "midnight:zswap-cc[v1]"), concatBytes(nonce,
      concatBytes(tokenType(domain, own), concatBytes(
      sliceBytes(toBytes32(cast(Native, value)), 0, 16),
      concatBytes(sliceBytes(toBytes32(select(isContract,
      cast(Native, 0), cast(Native, 1))), 0, 1), recipient))))))))
    when disclose(boolAnd(isContract, eq(recipient, own)))
      claimShielded(receive, disclose(sha256(concatBytes(
        bytes(21, "midnight:zswap-cc[v1]"), concatBytes(nonce,
        concatBytes(tokenType(domain, own), concatBytes(
        sliceBytes(toBytes32(cast(Native, value)), 0, 16),
        concatBytes(sliceBytes(toBytes32(select(isContract,
        cast(Native, 0), cast(Native, 1))), 0, 1), recipient))))))))
    return coinNonce : Bytes32 := disclose(nonce)
    return coinColor : Bytes32 := disclose(tokenType(domain, own))
    return coinValue : UInt 128 := cast(UInt 128, value)
  end
end
