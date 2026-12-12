import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit independentReceiveInputs where
  private nonceA : Bytes32
  private nonceB : Bytes32
  private color : Bytes32
  private amountA : UInt 128
  private amountB : UInt 128
  private active : Bool
end

noctium_circuit qualifiedSendInputs where
  private nonce : Bytes32
  private sendAmount : UInt 128
  private isContract : Bool
  private recipient : Bytes32
end

noctium_circuit immediateSendInputs where
  private nonce : Bytes32
  private color : Bytes32
  private amount : UInt 128
  private sendAmount : UInt 128
  private isContract : Bool
  private recipient : Bytes32
end

noctium_contract ShieldedOperations where
  tree pot : Bytes32 => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }

  entry receive uses independentReceiveInputs where
    receiveShielded(disclose(nonceA), disclose(color), disclose(amountA))
    when disclose(active) receiveShielded(disclose(nonceB), disclose(color), disclose(amountB))
  end

  entry send uses qualifiedSendInputs where
    sendShielded(pot, disclose(nonce), disclose(sendAmount), disclose(isContract), disclose(recipient)) as result
  end

  entry sendImmediate uses immediateSendInputs where
    sendImmediateShielded(disclose(nonce), disclose(color), disclose(amount),
      disclose(sendAmount), disclose(isContract), disclose(recipient)) as result
  end
end

private def selected (name : String) : Entrypoint :=
  (ShieldedOperations.entrypoints.find? (·.name == name)).getD
    {name := "missing", circuit := {name := "missing"}}

#guard ShieldedOperations.entrypoints.length == 3 &&
  ShieldedOperations.entrypoints.all fun ep =>
    (Disclosure.entrypoint ep).isOk &&
    (ep.validate Capabilities.source ShieldedOperations.state).isOk

#guard match (selected "receive").effects, (selected "receive").effectGuards with
  | [.readContractAddress _, .shielded .receive ..,
      .readContractAddress _, .shielded .receive ..], [none, none, some _, some _] =>
    (selected "receive").returns.isEmpty
  | _, _ => Bool.false

private def sendShape (ep : Entrypoint) (immediate : _root_.Bool) : _root_.Bool := Id.run do
  let [view] := ep.returnViews | return Bool.false
  unless view.name == "result" && view.type == Midnight.ShieldedSendResult.type &&
      view.fields.length == 11 && view.packedBytesFields.map (·.leafOffset) == [1, 33, 66, 98] do
    return Bool.false
  let .ok plan := Backend.Impact.lower ShieldedOperations.state ep | return Bool.false
  let claims := plan.operations.filter fun operation => match operation with
    | .shielded .. | .claimShielded .. => Bool.true
    | _ => Bool.false
  unless claims.all (fun operation => operation.fieldGroups.length == 6) do return Bool.false
  let kinds := claims.map fun operation => match operation with
    | .shielded action .. => action.name
    | .claimShielded claim _ => claim.name
    | _ => "unexpected"
  unless kinds == ["spendShieldedInput", "outputShielded", "receive", "outputShielded", "receive"] do
    return Bool.false
  let correctSource := claims.any fun operation => match operation with
    | .shielded (.input _ staged) .. => immediate == staged
    | _ => Bool.false
  return correctSource && (ep.effectGuards.filter Option.isSome).length == 3

#guard sendShape (selected "send") Bool.false
#guard sendShape (selected "sendImmediate") Bool.true

-- The runtime has no ledger index for a same-operation input.
#guard match Entrypoint.validateEffectBindings Capabilities.source []
    (.shielded (.input (.uint (2 ^ 64 - 1) 1) Bool.true) (.bytes32Literal (List.replicate 32 0))
      (.bytes32Literal (List.replicate 32 0)) (.uint (2 ^ 128 - 1) 5) (.bytes32Literal (List.replicate 32 0))) [] with
  | .error message => message.contains "index zero"
  | .ok _ => Bool.false

-- Staging and the visibility of its guard both require explicit disclosure.
private def receivesWithoutDisclosure (hideGuard : _root_.Bool) : Entrypoint :=
  let ep := selected "receive"
  if hideGuard then
    {ep with effectGuards := [none, none, some (.ref "active"), some (.ref "active")]}
  else
    {ep with effects := ep.effects.map fun effect => match effect with
      | .shielded .receive _ color amount address => .shielded .receive (.ref "nonceA") color amount address
      | _ => effect}

#guard (Disclosure.entrypoint (receivesWithoutDisclosure Bool.false)).isOk == Bool.false
#guard (Disclosure.entrypoint (receivesWithoutDisclosure Bool.true)).isOk == Bool.false

-- A conditional spend would leave the following removal and outputs unconditional.
private def guardedInputRejected (ep : Entrypoint) : _root_.Bool := Id.run do
  let guards := (ep.effects.zip ep.effectGuards).map fun (effect, guard) =>
    match effect with
    | .shielded (.input ..) .. => some (.bool Bool.true)
    | _ => guard
  let altered := {ep with effectGuards := guards}
  let .error diagnostic := altered.validate Capabilities.source ShieldedOperations.state
    | return Bool.false
  return diagnostic.message.contains "native guards" &&
    !(Backend.Impact.lower ShieldedOperations.state altered).isOk

#guard guardedInputRejected (selected "send")
#guard guardedInputRejected (selected "sendImmediate")
