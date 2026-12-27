import Noctium.Frontend

open scoped Noctium

/- One escrow per contract. The funder initializes eligibilityTag with the
domain-17 commitment to a fresh secret and a beneficiary identifier, and locked
with the grant amount. Both credited and payee start at zero. Only the secret
is private. Release records a public credit. Settlement is external. -/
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
