import Noctium.Frontend

open scoped Noctium

private def orderedPairWire : Noctium.Helpers.Wire.Codec := {
  payload := .structure "OrderedInterfaceCalls.Pair"
  frameBytes := 2
  composites := {structures := [{
    id := "OrderedInterfaceCalls.Pair"
    fields := [
      {name := "amount", type := .scalar (.uint 255)},
      {name := "accepted", type := .scalar .bool}
    ]
  }]}
}

noctium_witness_circuit orderedPairInput using orderedPairWire where
  private request : Payload orderedPairWire
  output pair := disclose(request)
end

noctium_interface AmountService where
  entry readPair accepts [
    payload := fields(amount : UInt 8, accepted : Bool)
  ] yields [
    receipt := fields(amount : UInt 8, accepted : Bool)
  ]
end

noctium_contract OrderedPairTarget where
  cell calls : UInt 8
  entry readPair uses orderedPairInput arguments [request] where
    write calls := 1
    return pair
  end
end

noctium_implements OrderedPairTarget implements AmountService

noctium_circuit orderedCallInputs where
  public firstTarget : Bytes32
  public secondTarget : Bytes32
  public secondEnabled : Bool
  private firstOpening : Native
  private firstAmount : UInt 8
  private firstAccepted : Bool
  private firstExpectedAmount : UInt 8
  private firstExpectedAccepted : Bool
  private secondOpening : Native
  private secondAmount : UInt 8
  private secondAccepted : Bool
  private secondExpectedAmount : UInt 8
  private secondExpectedAccepted : Bool
end

noctium_contract OrderedPairCaller where
  entry forward uses orderedCallInputs where
    claimContractCall(firstTarget, disclose(callCommitment(
      OrderedPairTarget, AmountService, "readPair", firstOpening,
      [payload := fields(firstAmount, firstAccepted)],
      [receipt := fields(firstExpectedAmount, firstExpectedAccepted)])))
    when secondEnabled claimContractCall(secondTarget, disclose(callCommitment(
      OrderedPairTarget, AmountService, "readPair", secondOpening,
      [payload := fields(secondAmount, secondAccepted)],
      [receipt := fields(secondExpectedAmount, secondExpectedAccepted)])))
    return firstObserved : UInt 8 := disclose(firstExpectedAmount)
    return secondObserved : UInt 8 := disclose(select(secondEnabled, secondExpectedAmount,
      cast(UInt 8, 0)))
  end
end
