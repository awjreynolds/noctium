import Noctium.Frontend

open scoped Noctium

/- One escrow per contract. Only the credential is private. The funder sets the domain-17
tag and the grant. Release records credit for external settlement and clears locked.
A second release fails "escrow has no funds" before "beneficiary already credited".
The latter guard stays because the authenticated escrow proof uses the zero-credit check. -/
noctium_circuit proveEligibility where
  public beneficiary : Native
  public tag : Native
  private credential : Native
  assert eq(poseidon2(17, credential, beneficiary), tag), "credential does not match the beneficiary"
end

noctium_contract EligibilityEscrow where
  cell eligibilityTag : Native
  cell locked : UInt 64
  cell credited : UInt 64
  cell payee : Native
  constructor(eligibilityTag : Native, locked : UInt 64) where
    initialize eligibilityTag := eligibilityTag
    initialize locked := locked
  end
  entry release uses proveEligibility where
    read eligibilityTag as registered
    assert eq(registered, tag), "registered does not match tag"
    read locked as funded
    assert eq(eq(funded, 0), false), "escrow has no funds"
    read credited as previousCredit
    assert eq(previousCredit, 0), "beneficiary already credited"
    write locked := 0
    write credited := funded
    write payee := beneficiary
  end
end
