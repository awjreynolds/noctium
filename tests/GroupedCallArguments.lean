import Noctium.Compiler

open scoped Noctium
open Noctium

private def orderWire : Helpers.Wire.Codec := {
  payload := .structure "Checkout.Order"
  frameBytes := 3
  composites := {structures := [{id := "Checkout.Order", fields := [
    {name := "amount", type := .scalar (.uint 255)},
    {name := "fee", type := .scalar (.uint 255)},
    {name := "approved", type := .scalar .bool}
  ]}]}
}

private def receiptWire : Helpers.Wire.Codec := {
  payload := .structure "Checkout.Receipt"
  frameBytes := 2
  composites := {structures := [{id := "Checkout.Receipt", fields := [
    {name := "paid", type := .scalar (.uint 255)},
    {name := "approved", type := .scalar .bool}
  ]}]}
}

noctium_witness_circuit orderInput using orderWire, receiptWire where
  private request : Payload orderWire
  output receipt := disclose(record(Payload receiptWire, {
    paid := field(request, amount), approved := field(request, approved)}))
end

noctium_interface Checkout where
  entry pay accepts [order := fields(amount : UInt 8, fee : UInt 8, approved : Bool)]
    yields [receipt := fields(paid : UInt 8, approved : Bool)]
end

noctium_contract OrderTarget where
  cell calls : UInt 8
  entry pay uses orderInput arguments [request] where
    write calls := 1
    return receipt
  end
end

noctium_implements OrderTarget implements Checkout

noctium_uint_type OrderCount := UInt 8

noctium_circuit orderVaultInput where
  public target : ContractRef Checkout
  public enabled : Bool
  private requested : UInt 8
  private charge : UInt 8
end

noctium_contract OrderVault where
  cell total : UInt 8
  cell accepted : Bool
  entry forward uses orderVaultInput where
    if enabled then {
      let receipt := call target.pay({
        approved := true, fee := disclose(charge), amount := disclose(requested)})
      write total := disclose(receipt.paid)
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

private def recordArgument : _root_.Bool := Id.run do
  let [ep] := OrderVault.entrypoints | return Bool.false
  let [site] := ep.continuations | return Bool.false
  let .claimContractCall _ _ (.disclose _ (.transientHash claimed)) :=
      ep.effects.headD (.require (.bool Bool.false)) | return Bool.false
  let env : EvalEnv := [(site.opening, .native 101), ("requested", .uint 255 7),
    ("charge", .uint 255 3)] ++
    (site.wires.zip [.uint 255 7, .bool Bool.true])
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let .ok plan := Backend.Impact.lowerLedger OrderVault.state ep | return Bool.false
  let check := fun candidate =>
    Compiler.nativePlanJsonChecked .current `OrderVault OrderVault.state none candidate plan
  let .ok json := check ep | return Bool.false
  let .ok sites := (json.getObjVal? "continuations").bind Lean.Json.getArr? | return Bool.false
  let some emitted := sites[0]? | return Bool.false
  let .ok layout := emitted.getObjVal? "layout" | return Bool.false
  let .ok (.obj fields) := emitted.getObjVal? "arguments" | return Bool.false
  let refused := fun changed expected =>
    match check {ep with continuations := [changed]} with
    | .error message => message == expected
    | .ok _ => Bool.false
  let claim := "typed call does not match its ordered guarded claim"
  let distinct := "typed call argument record requires a name and distinct fields"
  let positions := List.range site.arguments.length
  return site.argumentGroup == some "order" &&
    site.arguments.map (·.name) == ["amount", "fee", "approved"] &&
    (claimed.mapM fun (value : Expr .native) => Expr.eval ctx env value).toOption ==
      some [101, 7, 3, 1, 7, 1] &&
    (layout.getObjVal? "argumentGroup").toOption == some (.str "order") &&
    (emitted.getObjVal? "interfaceDigest").toOption ==
      some (.str "be860ef8a639cc967586743364b7c3ded5e7264add7f2841262f08748187ce3f") &&
    fields.toList.map Prod.fst == ["amount", "approved", "fee"] &&
    refused {site with argumentGroup := some ""} distinct &&
    refused {site with arguments := site.arguments.reverse} claim &&
    positions.all (fun i => refused {site with arguments := site.arguments.eraseIdx i} claim) &&
    positions.all (fun i => positions.all fun j => i == j ||
      refused {site with arguments := site.arguments.modify i fun field =>
        {field with name := (site.arguments.map (·.name)).getD j ""}} distinct)

#guard recordArgument

open Lean Elab Command in
private def refusal (fields : Array (TSyntax `noctium_record_field)) : CommandElabM String := do
  let before ← get
  let declaration ← (set_option hygiene false in `(command| noctium_contract FaultyOrder where
    entry forward uses orderVaultInput where
      let receipt := call target.pay({$fields,*})
    end
  end))
  let thrown ← try elabCommand declaration; pure "" catch error => error.toMessageData.toString
  let logged ← ((← get).messages.toList.drop before.messages.toList.length).mapM (·.data.toString)
  modify fun _ => before
  pure (String.intercalate "\n" (logged ++ [thrown]))

open Lean Elab Command in
#guard_msgs in
run_cmd do
  let given := fun (name : String) (value : TSyntax `nlexpr) =>
    `(noctium_record_field| $(mkIdent (.mkSimple name)):ident := $value)
  let right ← ["amount", "fee", "approved"].toArray.mapM fun name => do
    given name (← if name == "approved" then `(nlexpr| true) else `(nlexpr| 7))
  let expect := fun (label : String) (fields : Array (TSyntax `noctium_record_field))
      (message : String) => do
    let found ← refusal fields
    unless (found.splitOn message).length == 2 &&
        (found.splitOn "Expected fields: amount, fee, approved").length == 2 do
      throwError "{label}: expected '{message}', found '{found}'"
  unless (← refusal right).trimAscii.isEmpty do throwError "correct record refused"
  unless (← refusal right.reverse).trimAscii.isEmpty do throwError "source order changed the call"
  for (name, i) in ["amount", "fee", "approved"].zipIdx do
    let value ← if name == "approved" then `(nlexpr| true) else `(nlexpr| 7)
    let wrong ← if name == "approved" then `(nlexpr| 7) else `(nlexpr| true)
    let nominal ← `(nlexpr| cast($(mkIdent `OrderCount):ident, 7))
    let unknown ← given (name ++ "x") value
    expect s!"missing {name}" (right.eraseIdx! i) s!"argument 'order' misses field '{name}'"
    expect s!"unknown {name}" (right.set! i unknown) s!"argument 'order' has unknown field '{name}x'"
    expect s!"extra {name}" (right.push unknown) s!"argument 'order' has unknown field '{name}x'"
    expect s!"doubled {name}" (right.push right[i]!) s!"argument 'order' repeats field '{name}'"
    expect s!"type {name}" (right.set! i (← given name wrong))
      s!"argument 'order', field '{name}': Noctium expression type mismatch"
    expect s!"nominal {name}" (right.set! i (← given name nominal))
      s!"argument 'order', field '{name}': "
    expect s!"spread {name}" (right.set! i (← `(noctium_record_field| ..$value)))
      "argument 'order' takes each field by name"

noctium_interface OrderLog where
  entry note accepts [item := fields(count : UInt 8)] yields []
end

noctium_circuit orderLogInput where
  public journal : ContractRef OrderLog
end

noctium_contract OrderLogCaller where
  entry record uses orderLogInput where
    call journal.note({count := 7})
  end
end

/-- error: argument 'item' is one record. Write 'call target.note({count := value})' -/
#guard_msgs (substring := true) in
noctium_contract ListedOrder where
  entry record uses orderLogInput where
    call journal.note(7)
  end
end

/-- error: use call target.note({count := value}) for one record argument -/
#guard_msgs (substring := true) in
noctium_contract ExplicitOrder where
  entry record uses orderLogInput where
    claimContractCall(journal, disclose(callCommitment("note", 1, [item := fields(7)], [])))
  end
end

noctium_interface SwappedCheckout where
  entry pay accepts [order := fields(fee : UInt 8, amount : UInt 8, approved : Bool)]
    yields [receipt := fields(paid : UInt 8, approved : Bool)]
end

/-- error: entry 'pay' does not match interface 'SwappedCheckout'. Take 'order' as one record with scalar fields in order: fee, amount, approved -/
#guard_msgs (substring := true) in
noctium_implements OrderTarget implements SwappedCheckout

noctium_interface CountedCheckout where
  entry pay accepts [order := fields(amount : OrderCount, fee : UInt 8, approved : Bool)]
    yields [receipt := fields(paid : UInt 8, approved : Bool)]
end

/-- error: entry 'pay' does not match interface 'CountedCheckout' -/
#guard_msgs (substring := true) in
noctium_implements OrderTarget implements CountedCheckout

noctium_circuit countedInput where
  public target : ContractRef CountedCheckout
end

/-- error: 'pay' does not take one flat record of scalar fields. Use callCommitment for other layouts -/
#guard_msgs (substring := true) in
noctium_contract CountedCaller where
  entry forward uses countedInput where
    let receipt := call target.pay({amount := cast(OrderCount, 7), fee := 3, approved := true})
  end
end

private def nestedOrderWire : Helpers.Wire.Codec := {
  payload := .structure "Checkout.Nested"
  frameBytes := 3
  composites := {structures := orderWire.composites.structures ++
    [{id := "Checkout.Nested", fields := [{name := "inner", type := .structure "Checkout.Order"}]}]}
}

noctium_witness_circuit nestedInput using orderWire, nestedOrderWire, receiptWire where
  private request : Payload nestedOrderWire
  output receipt := disclose(record(Payload receiptWire, {
    paid := field(field(request, inner), amount), approved := field(field(request, inner), approved)}))
end

noctium_contract NestedOrderTarget where
  entry pay uses nestedInput arguments [request] where
    return receipt
  end
end

/-- error: entry 'pay' does not match interface 'Checkout'. Take 'order' as one record with scalar fields in order: amount, fee, approved -/
#guard_msgs (substring := true) in
noctium_implements NestedOrderTarget implements Checkout

noctium_circuit tupleInput where
  private request : [UInt 8, UInt 8, Bool]
  output first : UInt 8 := disclose(tupleAt(request, 0))
end

noctium_contract TupleOrderTarget where
  entry pay uses tupleInput arguments [request] where
    return paid : UInt 8 := first
  end
end

/-- error: entry 'pay' does not match interface 'Checkout'. Take 'order' as one record with scalar fields in order: amount, fee, approved -/
#guard_msgs (substring := true) in
noctium_implements TupleOrderTarget implements Checkout

noctium_interface MixedOrder where
  entry pay accepts [order := fields(amount : UInt 8), tip : UInt 8] yields []
end

noctium_circuit mixedInput where
  public target : ContractRef MixedOrder
end

/-- error: 'pay' does not take one flat record of scalar fields. Use callCommitment for other layouts -/
#guard_msgs (substring := true) in
noctium_contract MixedRecordCaller where
  entry forward uses mixedInput where
    call target.pay({amount := 7, tip := 3})
  end
end

/-- error: call requires scalar arguments or one flat record of scalar fields. Use callCommitment for other layouts -/
#guard_msgs (substring := true) in
noctium_contract MixedListCaller where
  entry forward uses mixedInput where
    call target.pay(7, 3)
  end
end

noctium_interface DottedCheckout where
  entry pay accepts [order := fields(inner.amount : UInt 8, inner.fee : UInt 8, inner.approved : Bool)]
    yields [receipt := fields(paid : UInt 8, approved : Bool)]
end

/-- error: field 'inner.amount' of 'pay' needs one direct name -/
#guard_msgs (substring := true) in
noctium_implements NestedOrderTarget implements DottedCheckout

noctium_circuit dottedInput where
  public target : ContractRef DottedCheckout
end

/-- error: 'pay' does not take one flat record of scalar fields. Use callCommitment for other layouts -/
#guard_msgs (substring := true) in
noctium_contract DottedCaller where
  entry forward uses dottedInput where
    let receipt := call target.pay({inner.amount := 7, inner.fee := 3, inner.approved := true})
  end
end

private def markedOrderWire : Helpers.Wire.Codec := {
  payload := .structure "Checkout.Marked"
  frameBytes := 3
  composites := {structures := [{id := "Checkout.Marked", fields := [
    {name := "amount", type := .scalar (.uint 255)},
    {name := "fee", type := .scalar (.uint 255)},
    {name := "marker", type := .unit},
    {name := "approved", type := .scalar .bool}
  ]}]}
}

noctium_witness_circuit markedInput using markedOrderWire, receiptWire where
  private request : Payload markedOrderWire
  output receipt := disclose(record(Payload receiptWire, {
    paid := field(request, amount), approved := field(request, approved)}))
end

noctium_contract MarkedOrderTarget where
  entry pay uses markedInput arguments [request] where
    return receipt
  end
end

/-- error: entry 'pay' does not match interface 'Checkout'. Take 'order' as one record with scalar fields in order: amount, fee, approved -/
#guard_msgs (substring := true) in
noctium_implements MarkedOrderTarget implements Checkout

private def wrappedOrderWire : Helpers.Wire.Codec := {
  payload := .structure "Checkout.Wrapped"
  frameBytes := 3
  composites := {structures := [
    {id := "Checkout.Units", fields := [{name := "units", type := .scalar (.uint 255)}]},
    {id := "Checkout.Wrapped", fields := [
      {name := "amount", type := .structure "Checkout.Units"},
      {name := "fee", type := .scalar (.uint 255)},
      {name := "approved", type := .scalar .bool}
    ]}]}
}

noctium_witness_circuit wrappedInput using wrappedOrderWire, receiptWire where
  private request : Payload wrappedOrderWire
  output receipt := disclose(record(Payload receiptWire, {
    paid := field(request, fee), approved := field(request, approved)}))
end

noctium_contract WrappedOrderTarget where
  entry pay uses wrappedInput arguments [request] where
    return receipt
  end
end

/-- error: entry 'pay' does not match interface 'Checkout'. Take 'order' as one record with scalar fields in order: amount, fee, approved -/
#guard_msgs (substring := true) in
noctium_implements WrappedOrderTarget implements Checkout

noctium_interface Ping where
  entry ping accepts [] yields []
end

noctium_circuit pingInput where
  public target : ContractRef Ping
end

noctium_contract PingCaller where
  entry forward uses pingInput where
    call target.ping()
  end
end

private def emptyRecordRefused : _root_.Bool := Id.run do
  let [ep] := PingCaller.entrypoints | return Bool.false
  let [site] := ep.continuations | return Bool.false
  let .ok plan := Backend.Impact.lowerLedger PingCaller.state ep | return Bool.false
  let check := fun changed => Compiler.nativePlanJsonChecked .current `PingCaller PingCaller.state none
    {ep with continuations := [changed]} plan
  return (check site).isOk && match check {site with argumentGroup := some "order"} with
    | .error message => message == "typed call argument record requires a name and distinct fields"
    | .ok _ => Bool.false

#guard emptyRecordRefused
