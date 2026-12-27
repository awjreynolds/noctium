import Noctium.Frontend
open scoped Noctium

/- The page docs/development/exercises/voucher-operation.md states what the operation must do.
Keep the names and types of the inputs, the cells and the entrypoint. -/
noctium_circuit redeemInputs where
  public tag : Native
  public amount : UInt 32
  private code : Native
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
    read remaining as available
  end
end
