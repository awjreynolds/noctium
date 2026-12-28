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
  private requested : UInt 8
  output receipt := disclose(record(Payload receiptWire, {
    amount := requested, approved := eq(requested, cast(UInt 8, 7))}))
end

noctium_interface Payment where
  entry pay accepts [requested : UInt 8] yields [receipt := fields(amount : UInt 8, approved : Bool)]
end

noctium_contract PaymentTarget where
  cell paid : UInt 8
  entry pay uses paymentInput arguments [requested] where
    write paid := disclose(requested)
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

private def groupedBinding : _root_.Bool := Id.run do
  let [ep] := PaymentVault.entrypoints | return Bool.false
  let [site] := ep.continuations | return Bool.false
  let [.claimContractCall (.ref "target") (.bytes32Literal selector)
        (.disclose _ (.transientHash [.ref opening, .cast _ (.disclose _ (.ref "requested")),
          .cast _ (.ref amount), .cast _ (.ref approval)])),
       .writeCell "total" _ (.disclose _ (.ref paid)),
       .writeCell "accepted" _ (.disclose _ (.ref allowed)), _, _, _, _] := ep.effects
    | return Bool.false
  let .ok plan := Backend.Impact.lowerLedger PaymentVault.state ep | return Bool.false
  let check := fun candidate =>
    Compiler.nativePlanJsonChecked .current `PaymentVault PaymentVault.state none candidate plan
  let .ok json := check ep | return Bool.false
  let .ok sites := (json.getObjVal? "continuations").bind Lean.Json.getArr? | return Bool.false
  let some emitted := sites[0]? | return Bool.false
  let .ok layout := emitted.getObjVal? "layout" | return Bool.false
  let rejects := fun changed => !(check {ep with continuations := [changed]}).isOk
  return site.resultGroup == some "receipt" && site.guard.isSome &&
    (layout.getObjVal? "resultGroup").toOption == some (.str "receipt") &&
    selector == EntryPointHash.hash "pay" && site.opening == opening &&
    site.results == [("amount", .uint 255), ("approved", .bool)] &&
    site.wires == [amount, approval] && amount == paid && approval == allowed &&
    (ep.circuit.inputs.drop 3).map (·.name) == [opening, amount, approval] &&
    rejects {site with resultGroup := none} &&
    rejects {site with results := site.results.reverse} &&
    rejects {site with wires := site.wires.reverse} &&
    rejects {site with wires := [amount]} &&
    (Backend.Zkir.lowerEntrypoint PaymentVault.state ep).isOk

#guard groupedBinding

noctium_contract TwoPayments where
  entry forward uses vaultInput where
    let first := call target.pay(7)
    let second := call target.pay(9)
    return firstAmount : UInt 8 := disclose(first.amount)
    return secondAmount : UInt 8 := disclose(second.amount)
    return firstApproval : Bool := disclose(first.approved)
    return secondApproval : Bool := disclose(second.approved)
  end
end

private def orderedReceipts : _root_.Bool := Id.run do
  let [ep] := TwoPayments.entrypoints | return Bool.false
  let [first, second] := ep.continuations | return Bool.false
  let [a, b, c, d] := ep.returns | return Bool.false
  let refName := fun (o : Output) => match o.value with
    | .disclose _ (.ref name) => name
    | _ => ""
  let ordered := [a, c, b, d].map refName
  return ordered == first.wires ++ second.wires && ordered.eraseDups.length == 4 &&
    first.opening != second.opening && ordered != [b, c, a, d].map refName

#guard orderedReceipts

noctium_interface ReorderedPayment where
  entry pay accepts [requested : UInt 8] yields [receipt := fields(approved : Bool, amount : UInt 8)]
end

/-- error: Return 'receipt' with fields in order: approved, amount -/
#guard_msgs (substring := true) in
noctium_implements PaymentTarget implements ReorderedPayment

/-- error: bind the result with 'let receipt := call target.pay(arguments)' -/
#guard_msgs (substring := true) in
noctium_contract SkippedReceipt where
  entry forward uses vaultInput where
    call target.pay(7)
  end
end

/-- error: Use the projection inside the branch where 'receipt' is bound -/
#guard_msgs (substring := true) in
noctium_contract EscapedReceipt where
  entry forward uses vaultInput where
    if enabled then {
      let receipt := call target.pay(7)
    } else {}
    return observed : UInt 8 := disclose(receipt.amount)
  end
end

/-- error: bind the grouped result with 'let receipt := call target.pay(arguments)' -/
#guard_msgs (substring := true) in
noctium_contract ExplicitReceipt where
  entry forward uses vaultInput where
    claimContractCall(target, disclose(callCommitment("pay", 1, [7], [receipt := fields(7, true)])))
  end
end

noctium_uint_type PaymentAmount := UInt 8
noctium_uint_type PaymentCount := UInt 8

noctium_interface NamedPayment where
  entry pay accepts [] yields [receipt := fields(amount : PaymentAmount, approved : Bool)]
end

noctium_circuit namedPaymentInput where
  public target : ContractRef NamedPayment
end

noctium_contract NamedPaymentVault where
  entry forward uses namedPaymentInput where
    let result := call target.pay()
    return observed : PaymentAmount := disclose(result.amount)
  end
end

/-- error: nominal UInt values require an explicit cast and must match the target type -/
#guard_msgs (substring := true) in
noctium_contract WrongReceiptType where
  entry forward uses namedPaymentInput where
    let result := call target.pay()
    return observed : PaymentCount := disclose(result.amount)
  end
end

noctium_interface OneFieldPayment where
  entry pay accepts [] yields [receipt := fields(amount : UInt 8)]
end

noctium_circuit oneFieldInput where
  public target : ContractRef OneFieldPayment
end

noctium_contract SingleProjection where
  entry forward uses oneFieldInput where
    let reply := call target.pay()
    return seen : UInt 8 := disclose(reply.amount)
  end
end

/-- error: duplicate Noctium value 'reply' -/
#guard_msgs (substring := true) in
noctium_contract ReboundReceipt where
  entry forward uses oneFieldInput where
    let reply := call target.pay()
    let reply := call target.pay()
  end
end

noctium_interface GroupedRequest where
  entry pay accepts [request := fields(amount : UInt 8)] yields [receipt := fields(amount : UInt 8)]
end

noctium_circuit groupedRequestInput where
  public target : ContractRef GroupedRequest
end

/-- error: call requires scalar arguments. Use callCommitment for grouped arguments -/
#guard_msgs (substring := true) in
noctium_contract NoGroupedArguments where
  entry forward uses groupedRequestInput where
    let reply := call target.pay(7)
  end
end
