import tests.WitnessSource

open scoped Noctium

namespace TypedWitness

noctium_private_state CallerWallet where
  cell lastRequest : UInt 8
end

noctium_witness authenticateRequest(amount : UInt 8) : UInt 8

noctium_witness_circuit privatePairClaimInputs where
  private opening : Native
  private requestAmount : UInt 8
  private requestOkay : Bool
  private expected : UInt 8
  let authenticated := witness authenticateRequest(requestAmount)
  prove eq(authenticated, requestAmount)
  stage CallerWallet.lastRequest := authenticated
end

noctium_contract PairPrivateCaller where
  cell route : Bytes32
  entry forward uses privatePairClaimInputs where
    read route as target
    claimContractCall(target,
      disclose(callCommitment(PairCallArguments, "claim", opening,
        [request := fields(requestAmount, requestOkay)], [expected])))
  end
end

end TypedWitness
