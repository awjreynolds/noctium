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
  let refused := fun changed expected =>
    match check {ep with continuations := [changed]} with
    | .error message => message == expected
    | .ok _ => Bool.false
  return site.resultGroup == some "receipt" && site.guard.isSome &&
    (emitted.getObjVal? "interfaceDigest").toOption ==
      some (.str "d357a6e39bc3e8e270d4b7369972e05d8f077747e8a0073d4190fb59b36cfc43") &&
    (layout.getObjVal? "resultGroup").toOption == some (.str "receipt") &&
    selector == EntryPointHash.hash "pay" && site.opening == opening &&
    site.results == [("amount", .uint 255), ("approved", .bool)] &&
    site.wires == [amount, approval] && amount == paid && approval == allowed &&
    (ep.circuit.inputs.drop 3).map (·.name) == [opening, amount, approval] &&
    refused {site with resultGroup := none} "typed call result layout does not match its wires" &&
    refused {site with results := site.results.reverse} "typed call inputs must form a private ordered suffix" &&
    refused {site with wires := site.wires.reverse} "typed call does not match its ordered guarded claim" &&
    refused {site with wires := [amount]} "typed call does not match its ordered guarded claim" &&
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

private def receiptPreimages (a b : Nat) (approved : _root_.Bool) : List (List Nat) := Id.run do
  let [ep] := TwoPayments.entrypoints | return []
  let [first, second] := ep.continuations | return []
  let [amountA, flagA] := first.wires | return []
  let [amountB, flagB] := second.wires | return []
  let env : EvalEnv := [(first.opening, .native 101), (second.opening, .native 102),
    (amountA, .uint 255 a), (flagA, .bool approved), (amountB, .uint 255 b), (flagB, .bool Bool.false)]
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  return ep.effects.map fun effect =>
    match effect with
    | .claimContractCall _ _ (.disclose _ (.transientHash fields)) =>
      (fields.mapM fun (value : Expr .native) => Expr.eval ctx env value).toOption.getD []
    | _ => []

#guard receiptPreimages 7 9 Bool.true == [[101, 7, 7, 1], [102, 9, 9, 0]]
#guard receiptPreimages 9 7 Bool.true == [[101, 7, 9, 1], [102, 9, 7, 0]]
#guard receiptPreimages 7 9 Bool.false == [[101, 7, 7, 0], [102, 9, 9, 0]]

noctium_interface ReorderedPayment where
  entry pay accepts [requested : UInt 8] yields [receipt := fields(approved : Bool, amount : UInt 8)]
end

/-- error: entry 'pay' does not match interface 'ReorderedPayment'. Return 'receipt' with fields in order: approved, amount -/
#guard_msgs (substring := true) in
noctium_implements PaymentTarget implements ReorderedPayment

/-- error: bind the result with 'let receipt := call target.pay(arguments)' -/
#guard_msgs (substring := true) in
noctium_contract SkippedReceipt where
  entry forward uses vaultInput where
    call target.pay(7)
  end
end

/-- error: unknown Noctium value 'receipt.amount'. Use the projection inside the branch where 'receipt' is bound -/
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

/-- error: argument 'request' is one record. Write 'call target.pay({amount := value})' -/
#guard_msgs (substring := true) in
noctium_contract NoGroupedArguments where
  entry forward uses groupedRequestInput where
    let reply := call target.pay(7)
  end
end

noctium_witness_circuit optionalPayment where
  private amount : PaymentAmount
  output receipt := disclose(some(amount))
end

noctium_contract OptionalPaymentTarget where
  entry pay uses optionalPayment arguments [amount] where
    return receipt
  end
end

noctium_interface OptionalPayment where
  entry pay accepts [amount : PaymentAmount] yields [receipt := fields(is_some : Bool, value : PaymentAmount)]
end

noctium_implements OptionalPaymentTarget implements OptionalPayment

noctium_interface UntypedPayment where
  entry pay accepts [amount : PaymentAmount] yields [receipt := fields(is_some : Bool, value : UInt 8)]
end

/-- error: entry 'pay' does not match interface 'UntypedPayment' -/
#guard_msgs (substring := true) in
noctium_implements OptionalPaymentTarget implements UntypedPayment

noctium_interface CountPayment where
  entry pay accepts [amount : PaymentAmount] yields [receipt := fields(is_some : Bool, value : PaymentCount)]
end

/-- error: entry 'pay' does not match interface 'CountPayment' -/
#guard_msgs (substring := true) in
noctium_implements OptionalPaymentTarget implements CountPayment

private def nestedAmountWire : Helpers.Wire.Codec := {
  payload := .structure "Nested.Amount"
  frameBytes := 1
  composites := {structures := [{id := "Nested.Amount", fields := [{name := "units", type := .scalar (.uint 255)}]}]}
}

private def nestedReceiptWire : Helpers.Wire.Codec := {
  payload := .structure "Nested.Receipt"
  frameBytes := 2
  composites := {structures := nestedAmountWire.composites.structures ++ [{id := "Nested.Receipt", fields := [
    {name := "amount", type := .structure "Nested.Amount"},
    {name := "approved", type := .scalar .bool}
  ]}]}
}

noctium_witness_circuit nestedPayment using nestedAmountWire, nestedReceiptWire where
  private requested : UInt 8
  output receipt := disclose(record(Payload nestedReceiptWire, {
    amount := record(Payload nestedAmountWire, {units := requested}), approved := true}))
end

noctium_contract NestedPaymentTarget where
  entry pay uses nestedPayment arguments [requested] where
    return receipt
  end
end

/-- error: entry 'pay' does not match interface 'Payment'. Return 'receipt' with direct scalar or opaque fields -/
#guard_msgs (substring := true) in
noctium_implements NestedPaymentTarget implements Payment

noctium_circuit noPaymentInputs where
end

noctium_contract PackedPaymentTarget where
  list items : Bytes 1
  entry pay uses noPaymentInputs where
    headOrDefault items as (present, payload)
    returnMaybe receipt as (present, payload)
  end
end

noctium_interface PackedPayment where
  entry pay accepts [] yields [receipt := fields(is_some : Bool, value : UInt 8)]
end

/-- error: entry 'pay' does not match interface 'PackedPayment'. Return 'receipt' with direct scalar or opaque fields -/
#guard_msgs (substring := true) in
noctium_implements PackedPaymentTarget implements PackedPayment

noctium_interface BytePayment where
  entry pay accepts [] yields [receipt := fields(address : Bytes32)]
end

noctium_circuit bytePaymentInputs where
  public target : ContractRef BytePayment
  private expected : Bytes32
  private opening : Native
end

noctium_contract ExplicitBytePayment where
  entry forward uses bytePaymentInputs where
    claimContractCall(target, disclose(callCommitment("pay", opening, [], [receipt := fields(expected)])))
  end
end

/-- error: call requires one flat group of scalar or opaque fields, one scalar or unit. Use callCommitment for other layouts -/
#guard_msgs (substring := true) in
noctium_contract UnsupportedBytePayment where
  entry forward uses bytePaymentInputs where
    let receipt := call target.pay()
  end
end
