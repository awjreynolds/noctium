import Noctium.Frontend
import Noctium.Midnight.ShieldedCoinInfo

open scoped Noctium
open Noctium

private def coinWire := Noctium.Midnight.ShieldedCoinInfo.codec

noctium_witness_circuit shieldedMintStructuredInputs using coinWire where
  public domain : Bytes32
  private nonce : Bytes32
  public value : UInt 64
  public isContract : Bool
  public recipient : Bytes32
  public executing : Bytes32
  output coin := disclose(record(Payload coinWire, {
    nonce := nonce,
    color := tokenType(domain, executing),
    value := cast(UInt 128, value)
  }))
end

noctium_contract ShieldedMintStructuredReturn where
  entry mint uses shieldedMintStructuredInputs where
    readSelf as own
    assert eq(own, executing), "own does not match executing"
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
    return coin
  end
end
