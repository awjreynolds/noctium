import Noctium.Frontend

open scoped Noctium

namespace PrivateStateMixed

noctium_field_type Amount := Field
noctium_field_type Count := Field

private def receiptWire : Noctium.Helpers.Wire.Codec := {
  payload := .structure "MeterReceipt"
  frameBytes := 2
  composites := {structures := [{id := "MeterReceipt", fields := [
    {name := "amount", type := .scalar (.uint 255)},
    {name := "okay", type := .scalar .bool}
  ]}]}
}

noctium_private_state Wallet where
  cell saved : UInt 8
  cell enabled : Bool
  cell secret : JubjubScalar
  cell recipient : JubjubPoint
  cell receipt : Payload receiptWire
  cell amount : Amount
end

/-- error: add codec 'PrivateStateMixed.receiptWire' to the circuit's using clause -/
#guard_msgs in
noctium_witness_circuit missingReceiptCodec where
  read private Wallet.receipt as receipt
  output result : Bool := true
end

noctium_witness_circuit consume using receiptWire where
  public expected : UInt 8
  private replacement : JubjubScalar
  private replacementAmount : Amount
  read private Wallet.saved as previous
  read private Wallet.enabled as enabled
  read private Wallet.secret as secret
  read private Wallet.recipient as recipient
  read private Wallet.receipt as receipt
  read private Wallet.amount as previousAmount
  assert enabled, "enabled must hold"
  assert eq(expected, add(previous, uint(1))), "check failed: eq(expected, add(previous, uint(1)))"
  assert eq(jubjubMulGenerator(secret), recipient), "check failed: eq(jubjubMulGenerator(secret), recipient)"
  assert eq(field(receipt, amount), expected), "check failed: eq(field(receipt, amount), expected)"
  assert field(receipt, okay), "check failed: field(receipt, okay)"
  stage Wallet.saved := expected
  stage Wallet.enabled := false
  stage Wallet.secret := replacement
  stage Wallet.recipient := jubjubMulGenerator(replacement)
  stage Wallet.receipt := record(Payload receiptWire, {amount := uint(3), okay := false})
  stage Wallet.amount := add(previousAmount, replacementAmount)
  read private Wallet.receipt as stagedReceipt
  read private Wallet.amount as stagedAmount
  assert eq(field(stagedReceipt, amount), uint(3)), "check failed: eq(field(stagedReceipt, amount), uint(3))"
  assert eq(field(stagedReceipt, okay), false), "check failed: eq(field(stagedReceipt, okay), false)"
  assert eq(cast(Native, stagedAmount), cast(Native, add(previousAmount, replacementAmount))), "check failed: eq(cast(Native, stagedAmount), cast(Native, add(previousAmount, replacementAmount)))"
  output approved : Bool := disclose(field(receipt, okay))
  output units : UInt 8 := expected
  output releasedAmount : Native := cast(Native, disclose(stagedAmount))
end

noctium_witness_circuit consumeConditional using receiptWire where
  public expected : UInt 8
  public stageAgain : Bool
  read private Wallet.receipt as previous
  assert eq(field(previous, amount), expected), "check failed: eq(field(previous, amount), expected)"
  assert field(previous, okay), "check failed: field(previous, okay)"
  stage Wallet.receipt := record(Payload receiptWire, {amount := uint(3), okay := false})
  read private Wallet.receipt as first
  assert eq(field(first, amount), uint(3)), "check failed: eq(field(first, amount), uint(3))"
  assert eq(field(first, okay), false), "check failed: eq(field(first, okay), false)"
  if stageAgain then
    stage Wallet.receipt := record(Payload receiptWire, {amount := uint(7), okay := true})
  end
  read private Wallet.receipt as final
  let expectedFinalAmount := if stageAgain then uint(7) else uint(3)
  let expectedFinalOkay := if stageAgain then true else false
  assert eq(field(final, amount), expectedFinalAmount), "check failed: eq(field(final, amount), expectedFinalAmount)"
  assert eq(field(final, okay), expectedFinalOkay), "check failed: eq(field(final, okay), expectedFinalOkay)"
  output firstAmount : UInt 8 := disclose(field(first, amount))
  output firstOkay : Bool := disclose(field(first, okay))
  output finalAmount : UInt 8 := disclose(field(final, amount))
  output finalOkay : Bool := disclose(field(final, okay))
end

noctium_contract Meter where
  cell count : UInt 8
  constructor(initial : UInt 8) where initialize count := initial end
  entry advance uses consume where
    write count := units
    return accepted : Bool := approved
    return amountResult : Native := releasedAmount
  end
  entry advanceConditional uses consumeConditional where
    return firstReadAmount : UInt 8 := firstAmount
    return firstReadOkay : Bool := firstOkay
    return finalReadAmount : UInt 8 := finalAmount
    return finalReadOkay : Bool := finalOkay
  end
end

noctium_witness_circuit acceptsExplicitNativePrivateFieldStage where
  private raw : Native
  stage Wallet.amount := cast(Amount, raw)
end

/-- error: nominal Field values require an explicit cast and must match the target type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsImplicitNativePrivateFieldStage where
  private raw : Native
  stage Wallet.amount := raw
end

/-- error: nominal Field values require an explicit cast and must match the target type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsDistinctAliasPrivateFieldStage where
  private count : Count
  stage Wallet.amount := count
end

/-- error: nominal Field values require an explicit cast and must match the target type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsUndisclosedPrivateFieldOutput where
  read private Wallet.amount as amount
  output leaked : Native := amount
end

/-- error: private stage value does not match its declared Payload type -/
#guard_msgs in
noctium_witness_circuit badReceiptStage using receiptWire where
  stage Wallet.receipt := true
end

private def stageOnly : Noctium.Helpers.Program := {
  composites := receiptWire.composites
  declarations := [{
    id := ⟨0, 0⟩, name := "main", result := .unit
    body := [.stage "private" "receipt" (.composite receiptWire.payload)
      (.composite receiptWire.payload [.uint 255 3, .bool Bool.false]), .return none]
  }]
  exports := [{name := "main", target := ⟨0, 0⟩}]
}

#guard match Noctium.Control.compile stageOnly "main" with
  | .ok plan => (plan.getObjVal? "schemaVersion").toOption == some (Lean.toJson (2 : Nat))
  | .error _ => Bool.false

end PrivateStateMixed
