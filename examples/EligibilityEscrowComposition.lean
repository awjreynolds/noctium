import Noctium.Frontend

open scoped Noctium

/- The registry and vault have separate contract addresses and witnesses. The
registry validates one private credential. The vault claims the authorization
call before moving one public credit. Settlement requires an atomic intent. -/
noctium_circuit authorizeEligibility where
  private beneficiary : Native
  private tag : Native
  private credential : Native
  assert eq(poseidon2(17, credential, beneficiary), tag), "credential does not match the beneficiary"
end

noctium_contract EligibilityRegistry where
  cell eligibleBeneficiary : Native
  cell eligibilityTag : Native
  cell used : Bool
  constructor(eligibleBeneficiary : Native, eligibilityTag : Native) where
    initialize eligibleBeneficiary := eligibleBeneficiary
    initialize eligibilityTag := eligibilityTag
  end
  entry authorize uses authorizeEligibility arguments [beneficiary, tag] where
    read eligibleBeneficiary as registeredBeneficiary
    assert eq(registeredBeneficiary, beneficiary), "registeredBeneficiary does not match beneficiary"
    read eligibilityTag as registeredTag
    assert eq(registeredTag, tag), "registeredTag does not match tag"
    read used as spent
    assert eq(spent, false), "claim already spent"
    write used := true
  end
end

noctium_circuit escrowClaimInputs where
  private opening : Native
  private beneficiary : Native
  private tag : Native
end

noctium_contract EscrowVault where
  cell registry : Bytes32
  cell locked : UInt 64
  cell credited : UInt 64
  cell payee : Native
  constructor(registry : Bytes32, locked : UInt 64) where
    initialize registry := registry
    initialize locked := locked
  end
  entry release uses escrowClaimInputs where
    read registry as target
    claimContractCall(target,
      disclose(callCommitment(EligibilityRegistry, "authorize", opening,
        [beneficiary, tag], [])))
    read locked as funded
    assert eq(eq(funded, 0), false), "escrow has no funds"
    read credited as previousCredit
    assert eq(previousCredit, 0), "beneficiary already credited"
    write locked := 0
    write credited := funded
    write payee := disclose(beneficiary)
  end
end
