import Noctium.Compiler

open scoped Noctium
open Noctium

private def receiptWire : Helpers.Wire.Codec := {
  payload := .structure "Payment.Receipt"
  frameBytes := 2
  composites := {structures := [{id := "Payment.Receipt", fields := [
    {name := "amount", type := .scalar (.uint 255)},
    {name := "approved", type := .scalar .bool}
  ]}]}
}

noctium_witness_circuit paymentInput using receiptWire where
  private qty : UInt 8
  output receipt := disclose(record(Payload receiptWire, {
    amount := qty, approved := eq(qty, cast(UInt 8, 7))}))
end

noctium_interface Payment where
  entry pay accepts [requested : UInt 8] yields [receipt := fields(amount : UInt 8, approved : Bool)]
end

noctium_contract PaymentTarget where
  cell paid : UInt 8
  entry pay uses paymentInput arguments [qty] where
    write paid := disclose(qty)
    return receipt
  end
end

noctium_implements PaymentTarget implements Payment

noctium_circuit vaultInput where
  public target : ContractRef Payment
  public enabled : Bool
  private requested : UInt 8
end

noctium_contract PaymentVault where
  cell total : UInt 8
  cell accepted : Bool
  entry forward uses vaultInput where
    if enabled then {
      let receipt := call target.pay(disclose(requested))
      write total := disclose(receipt.amount)
      write accepted := disclose(receipt.approved)
    } else {
      write total := 0
      write accepted := false
    }
    read total as current
    read accepted as status
    return observed : UInt 8 := current
    return allowed : Bool := status
  end
end
