import Noctium.Frontend

open scoped Noctium

/- The registry and vault have separate contract addresses and witnesses. The
registry validates one private credential. The vault claims the authorization
call before moving one public credit. Settlement requires an atomic intent. -/
noctium_circuit authorizeEligibility where
  private beneficiary : Native
  private tag : Native
  private credential : Native
  assert eq(poseidon2(17, credential, beneficiary), tag)
end

noctium_contract EligibilityRegistry where
  cell eligibleBeneficiary : Native
  cell eligibilityTag : Native
  cell used : Bool
  entry authorize uses authorizeEligibility arguments [beneficiary, tag] where
    read eligibleBeneficiary as registeredBeneficiary
    require eq(registeredBeneficiary, beneficiary)
    read eligibilityTag as registeredTag
    require eq(registeredTag, tag)
    read used as spent
    require eq(spent, false)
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
  entry release uses escrowClaimInputs where
    read registry as target
    claimContractCall(target,
      disclose(callCommitment(EligibilityRegistry, "authorize", opening,
        [beneficiary, tag], [])))
    read locked as funded
    require eq(eq(funded, 0), false)
    read credited as previousCredit
    require eq(previousCredit, 0)
    write locked := 0
    write credited := funded
    write payee := disclose(beneficiary)
  end
end
