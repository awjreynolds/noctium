import Noctium.Frontend

open scoped Noctium

noctium_interface OrderedSiblingCounter where
  entry advance accepts [delta : Native] yields [result : Native]
end

noctium_circuit orderedSiblingIncrementInput where
  private delta : Native
end

noctium_contract OrderedSiblingCallee where
  cell total : Native
  entry advance uses orderedSiblingIncrementInput arguments [delta] where
    read total as previous
    write total := disclose(add(previous, delta))
    return result : Native := disclose(add(previous, delta))
  end
end

noctium_implements OrderedSiblingCallee implements OrderedSiblingCounter

noctium_circuit orderedSiblingCallerInput where
  public target : Bytes32
  private firstOpening : Native
  private firstDelta : Native
  private firstExpected : Native
  private secondOpening : Native
  private secondDelta : Native
  private secondExpected : Native
end

noctium_contract OrderedSiblingCaller where
  entry run uses orderedSiblingCallerInput where
    claimContractCall(target, disclose(callCommitment(
      OrderedSiblingCallee, OrderedSiblingCounter, "advance", firstOpening,
      [firstDelta], [firstExpected])))
    claimContractCall(target, disclose(callCommitment(
      OrderedSiblingCallee, OrderedSiblingCounter, "advance", secondOpening,
      [secondDelta], [secondExpected])))
    return firstObserved : Native := disclose(firstExpected)
    return secondObserved : Native := disclose(secondExpected)
  end
end
