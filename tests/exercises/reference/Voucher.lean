import Noctium.Frontend
open scoped Noctium

/- A voucher holds an amount behind a code. Whoever knows the code may spend
part of it. The code stays private. The tag and the amount are public. -/
noctium_circuit redeemInputs where
  public tag : Native
  public amount : UInt 32
  private code : Native
  assert eq(poseidon2(21, code, 0), tag), "check failed: eq(poseidon2(21, code, 0), tag)"
end

noctium_contract Voucher where
  cell voucherTag : Native
  cell remaining : UInt 32
  constructor(voucherTag : Native, remaining : UInt 32) where
    initialize voucherTag := voucherTag
    initialize remaining := remaining
  end
  entry redeem uses redeemInputs where
    read voucherTag as registered
    assert eq(registered, tag), "registered does not match tag"
    read remaining as available
    write remaining := sub(available, amount)
  end
end

#guard (Voucher.constructor.getD {}).initializers.map (·.state) ==
  ["voucherTag", "remaining"]
