import Noctium.Frontend.Core.Operations

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

namespace Frontend.Core.Internal

structure ShieldedCoinTerms where
  nonce : TSyntax `term
  color : TSyntax `term
  amount : TSyntax `term
  nonceTrace : LeafTrace
  colorTrace : LeafTrace
  amountTrace : LeafTrace

/-- Group the same expressions used in the ledger claims into the public
return. Each Bytes32 occupies two FAB chunks, ordered high chunk first. -/
def shieldedReturn (state : EntryEffects) (label : TSyntax `ident) (span : TSyntax `term)
    (coin : ShieldedCoinTerms) (present : Option (TSyntax `term) := none) :
    CommandElabM EntryEffects := do
  let name := label.getId.toString
  ensureFresh state.env label
  let mut values : Array (TSyntax `term) := #[]
  let mut packed : Array (TSyntax `term) := #[]
  let mut offset := 0
  if let some present := present then
    values := values.push (← `(Noctium.Expr.cast Noctium.Ty.native $present))
    offset := 1
  let mask (value : TSyntax `term) := match present with
    | none => pure value
    | some active => `(Noctium.Expr.select $active $value (Noctium.Expr.native 0))
  for bytes in [coin.nonce, coin.color] do
    let first := stringTerm s!"{name}_{values.size}"
    let second := stringTerm s!"{name}_{values.size + 1}"
    packed := packed.push (← `(Noctium.PackedBytesReturnField.mk $(natTerm offset)
      32 [$first, $second] [1, 31]))
    for i in [0, 1] do
      values := values.push (← mask (← `(Noctium.Expr.bytesField $bytes $(natTerm i))))
    offset := offset + 32
  values := values.push (← mask (← `(Noctium.Expr.cast Noctium.Ty.native $(coin.amount))))
  let mut fields := #[]
  let mut outputs := state.returns
  for value in values do
    let physical := s!"{name}_{fields.size}"
    if state.env.any (·.1 == physical) then
      throwErrorAt label s!"shielded return field '{physical}' collides with an input or read binding"
    let field := stringTerm physical
    fields := fields.push field
    outputs := outputs.push (← `(Noctium.Output.mk $field Noctium.Ty.native $value $span))
  let (environment, type) ← if present.isSome then do
      pure (← `(Noctium.Midnight.ShieldedSendResult.changeEnvironment),
        ← `(Noctium.Midnight.ShieldedSendResult.changeType))
    else do
      pure (← `(Noctium.Midnight.ShieldedCoinInfo.environment), ← `(Noctium.Midnight.ShieldedCoinInfo.type))
  let view ← `({
    name := $(stringTerm name)
    environment := $environment
    type := $type
    fields := [$fields,*]
    packedBytesFields := [$packed,*]
    : Noctium.ReturnView })
  pure {state with returns := outputs, returnViews := state.returnViews.push view}

end Frontend.Core.Internal

private def shieldedAddress (state : EntryEffects) (span guard : TSyntax `term) :
    CommandElabM (EntryEffects × TSyntax `term) := do
  let (name, nextLocal) := chooseBranchLocalName state.env state.usedLocalNames state.nextLocal
  let addressRead ← `(Noctium.Effect.readContractAddress $(stringTerm name))
  let state := {state with
    nextLocal
    usedLocalNames := name :: state.usedLocalNames
    terms := state.terms.push addressRead
    spans := state.spans.push span
    guards := state.guards.push guard}
  pure (state, ← `(@Noctium.Expr.ref (Noctium.Ty.bytes 32) $(stringTerm name)))

namespace Frontend.Core.Internal

partial def mentionsValue (values : List (TSyntax `term)) (source : Syntax) :
    _root_.Bool :=
  values.any (·.raw == source) || source.getArgs.any (mentionsValue values)

private partial def EntryEffects.isOwnAddress (state : EntryEffects)
    (address : TSyntax `nlexpr) : _root_.Bool :=
  match (readTree address).form with
  | .control (.disclose inner) | .control (.copyValue inner) => state.isOwnAddress inner.source
  | .control (.name name) =>
    (state.env.find? (·.1 == name.getId.toString)).any fun (_, _, value) =>
      state.ownAddresses.any (·.raw == value.raw)
  | _ => _root_.Bool.false

end Frontend.Core.Internal

private def coinMaximum : Nat := 2 ^ 128 - 1

private def coinFieldNames : List String := ["nonce", "color", "value"]

private def coinField (coin field : String) : TSyntax `ident :=
  mkIdent (Name.mkSimple s!"{coin}_{field}")

namespace Frontend.Core.Internal

def coinPayload (coin : String) : CommandElabM (TSyntax `nlleaves) := do
  let nonce := coinField coin "nonce"
  let color := coinField coin "color"
  let value := coinField coin "value"
  `(nlleaves| fields($nonce:ident, $color:ident, $value:ident))

private def ShieldedCoinTerms.bindings (coin : ShieldedCoinTerms) (name : String) : Bindings := [
  (s!"{name}_nonce", .bytes 32, coin.nonce),
  (s!"{name}_color", .bytes 32, coin.color),
  (s!"{name}_value", .uint coinMaximum, coin.amount)]

def EntryEffects.addCoin (state : EntryEffects) (name : TSyntax `ident)
    (binding : CoinBinding) (mustUse : _root_.Bool) : CommandElabM EntryEffects := do
  let key := name.getId.toString
  ensureFresh state.env name
  if (state.coins.lookup key).isSome then throwErrorAt name "duplicate coin '{key}'"
  pure {state with
    coins := (key, {binding with created := mustUse}) :: state.coins
    unusedCoins := if mustUse then name :: state.unusedCoins else state.unusedCoins}

def EntryEffects.bindCoin (state : EntryEffects) (name : TSyntax `ident)
    (coin : ShieldedCoinTerms) (binding : CoinBinding) (mustUse : _root_.Bool) :
    CommandElabM EntryEffects := do
  for field in coinFieldNames do
    ensureFresh state.env ⟨(coinField name.getId.toString field).raw.setInfo name.raw.getHeadInfo⟩
  let state ← state.addCoin name binding mustUse
  let key := name.getId.toString
  pure {state with
    env := coin.bindings key ++ state.env
    traces := [(s!"{key}_nonce", coin.nonceTrace), (s!"{key}_color", coin.colorTrace),
      (s!"{key}_value", coin.amountTrace)] ++ state.traces}

def EntryEffects.dropUnused (state : EntryEffects) (name : String) : EntryEffects :=
  {state with unusedCoins := state.unusedCoins.filter (·.getId.toString != name)}

def EntryEffects.takeCoin (state : EntryEffects) (name : TSyntax `ident)
    (condition : Option (TSyntax `nlexpr) := none) :
    CommandElabM (EntryEffects × ShieldedCoinTerms) := do
  let key := name.getId.toString
  let some binding := state.coins.lookup key
    | throwErrorAt name "'{key}' is not a Coin. A Coin comes from receiveCoin, sendCoin, mergeCoins, mintCoin or a declared Coin state"
  unless binding.owned do
    throwErrorAt name "'{key}' was paid out. The contract does not hold it"
  if binding.discarded then throwErrorAt name "coin '{key}' was discarded"
  let conditionName := condition.bind fun value => match (readTree value).form with
    | .control (.name id) => some id.getId.toString
    | _ => none
  if let some present := binding.condition then
    unless state.presentCoins.contains present || conditionName == some present do
      throwErrorAt name "the contract may not hold coin '{key}'. Use it inside `if {present} then`, or in a `when {present}` form"
  let values ← coinFieldNames.mapM fun field => do
    let some (_, _, value) := state.env.find? (·.1 == s!"{key}_{field}")
      | throwErrorAt name "coin '{key}' is not in scope"
    pure value
  let [nonce, color, amount] := values | throwErrorAt name "invalid coin '{key}'"
  let trace := fun field => (state.addressTraces.lookup s!"{key}_{field}").getD .raw
  let everyPath := condition.isNone || (conditionName.isSome && conditionName == binding.condition)
  pure (if everyPath then state.dropUnused key else state,
    {nonce, color, amount, nonceTrace := trace "nonce", colorTrace := trace "color",
      amountTrace := trace "value"})

private def EntryEffects.takeSpendable (state : EntryEffects) (name : TSyntax `ident) :
    CommandElabM (EntryEffects × ShieldedCoinTerms) := do
  if (state.coins.lookup name.getId.toString).any (·.beforeCheckpoint) then
    throwErrorAt name "coin '{name.getId}' is from before the checkpoint. A call can spend a coin that it received, minted or got as change only in the same part. Send or merge it before the checkpoint, or in a later call"
  state.takeCoin name

def EntryEffects.passCheckpoint (state : EntryEffects) (source : Syntax) :
    CommandElabM EntryEffects := do
  if let some name := state.unusedCoins.getLast? then
    throwErrorAt source "coin '{name.getId}' has no record at this checkpoint. If the rest of the call fails, the contract keeps the coin and loses its record. Store it before the checkpoint, and read it back after the checkpoint if you need it there. You can also send, merge or discard it before the checkpoint"
  pure {state with coins := state.coins.map fun (name, coin) =>
    (name, {coin with beforeCheckpoint := coin.beforeCheckpoint || coin.created})}

def unusedCoinError (names : List (TSyntax `ident)) : CommandElabM Unit := do
  if let some name := names.getLast? then
    throwErrorAt name "coin '{name.getId}' is not used on every path. Store, send, merge or return it on each one, or write `discard {name.getId}`"

def EntryEffects.pushEffect (state : EntryEffects) (span guard term : TSyntax `term) :
    EntryEffects :=
  {state with
    terms := state.terms.push term
    spans := state.spans.push span
    guards := state.guards.push guard}

end Frontend.Core.Internal

private def guardWithin (guard condition : TSyntax `term) : CommandElabM (TSyntax `term) :=
  match guard with
  | `(term| none) => `(some $condition)
  | `(term| some $outer) =>
    `(some (Noctium.GuardedExpression.activityGuardWithin $outer $condition))
  | _ => throwError "invalid coin operation guard"

private def bytes32Equal (left right : TSyntax `term) : CommandElabM (TSyntax `term) :=
  `(Noctium.Expr.select
    (Noctium.Expr.eq (Noctium.Expr.bytesField $left 0) (Noctium.Expr.bytesField $right 0))
    (Noctium.Expr.eq (Noctium.Expr.bytesField $left 1) (Noctium.Expr.bytesField $right 1))
    (Noctium.Expr.bool _root_.Bool.false))

private def claimOwnCoin (state : EntryEffects) (span guard self : TSyntax `term)
    (coin : ShieldedCoinTerms) : CommandElabM EntryEffects := do
  pure (state.pushEffect span guard (← `(Noctium.Effect.claimShielded
    Noctium.ShieldedClaimKind.receive (Noctium.Wire.shieldedActionDigest
      Noctium.ShieldedAction.receive $(coin.nonce) $(coin.color) $(coin.amount) $self))))

private def payOwnCoin (state : EntryEffects) (span guard self : TSyntax `term)
    (coin : ShieldedCoinTerms) : CommandElabM EntryEffects := do
  let paid ← `(Noctium.Effect.shielded
    (Noctium.ShieldedAction.output (Noctium.Expr.bool _root_.Bool.true))
    $(coin.nonce) $(coin.color) $(coin.amount) $self)
  claimOwnCoin (state.pushEffect span guard paid) span guard self coin

private inductive CoinRecipient where
  | own
  | user (key : TSyntax `term)
  | unknown (isContract address : TSyntax `term)

private def CoinRecipient.isOwn : CoinRecipient → _root_.Bool
  | .own => _root_.Bool.true
  | .user _ | .unknown .. => _root_.Bool.false

namespace Frontend.Core.Internal

private def EntryEffects.settlesOwn (state : EntryEffects) (coin : String) : _root_.Bool :=
  let names := state.usedLocalNames
  names.contains s!"{coin}_isOwn" || (names.zip (names.drop 1)).contains ("discard", coin)

end Frontend.Core.Internal

private def payCoin (state : EntryEffects) (span guard self : TSyntax `term)
    (recipient : CoinRecipient) (name : TSyntax `ident) (coin : ShieldedCoinTerms) :
    CommandElabM EntryEffects := do
  let pay := fun (state : EntryEffects) (tag address : TSyntax `term) => do
    pure (state.pushEffect span guard (← `(Noctium.Effect.shielded
      (Noctium.ShieldedAction.output $tag)
      $(coin.nonce) $(coin.color) $(coin.amount) $address)))
  match recipient with
  | .own =>
    let state ← payOwnCoin state span guard self coin
    state.bindCoin name coin {owned := _root_.Bool.true} _root_.Bool.true
  | .user key =>
    let state ← pay state (← `(Noctium.Expr.bool _root_.Bool.false)) key
    state.bindCoin name coin {} _root_.Bool.false
  | .unknown isContract address =>
    let isOwn ← `(Noctium.Expr.select $isContract $(← bytes32Equal address self)
      (Noctium.Expr.bool _root_.Bool.false))
    if state.settlesOwn name.getId.toString then
      let isOwnName := s!"{name.getId}_isOwn"
      let state ← pay state isContract address
      let state ← claimOwnCoin state span (← guardWithin guard isOwn) self coin
      let state ← state.bindCoin name coin
        {owned := _root_.Bool.true, ownWhen := some isOwnName} _root_.Bool.true
      ensureFresh state.env (mkIdentFrom name (Name.mkSimple isOwnName))
      pure {state with env := (isOwnName, .bool, isOwn) :: state.env}
    else
      let refused ← `(Noctium.Effect.require
        (Noctium.Expr.eq $isOwn (Noctium.Expr.bool _root_.Bool.false)))
      let state ← pay (state.pushEffect span guard refused) isContract address
      state.bindCoin name coin {} _root_.Bool.false

private def coinRecipient (state : EntryEffects) (recipient : TSyntax `nlcoinrecipient) :
    CommandElabM CoinRecipient := do
  match recipient with
  | `(nlcoinrecipient| contractOrUser($tag:nlexpr, $address:nlexpr)) =>
    if let some role ← nominalBytes32Of state address "contractOrUser" then
      unless role == .contractAddress && boolLiteralValue? tag == some _root_.Bool.true do
        throwErrorAt address "this value already has an address type. Give it as the recipient"
      if state.isOwnAddress address then return .own
    let value ← checkedExpression state.env address (.bytes 32)
    match (readTree tag).form with
    | .number (.boolean Bool.false) => pure (.user value)
    | _ => pure (.unknown (← checkedExpression state.env tag .bool) value)
  | `(nlcoinrecipient| $address:nlexpr) =>
    let role ← nominalBytes32Of state address "a coin recipient"
    let value ← checkedExpression state.env address (.bytes 32)
    if state.isOwnAddress address then return .own
    match role with
      | some .contractAddress =>
        pure (.unknown (← `(Noctium.Expr.bool _root_.Bool.true)) value)
      | some .zswapCoinPublicKey => pure (.user value)
      | some .userAddress =>
        throwErrorAt address "a UserAddress cannot hold a shielded coin. Use the user's ZswapCoinPublicKey"
      | none =>
        throwErrorAt address "a coin recipient must be a ContractAddress or a ZswapCoinPublicKey. For raw bytes use contractOrUser(isContract, bytes)"
  | _ => throwErrorAt recipient "expected a coin recipient"

private partial def offeredCoinFields (state : EntryEffects) (offered : TSyntax `nlexpr)
    (wrap : TSyntax `nlexpr → CommandElabM (TSyntax `nlexpr)) :
    CommandElabM (Bindings × List (TSyntax `nlexpr)) := do
  match (readTree offered).form with
  | .control (.disclose inner) =>
    offeredCoinFields state inner.source fun value => do wrap (← `(nlexpr| disclose($value)))
  | .control (.name name) =>
    let key := name.getId.toString
    unless state.offeredCoins.contains key do
      throwErrorAt name "receiveCoin takes an OfferedCoin input or fields(nonce, color, value)"
    let names := coinFieldNames.map fun field => s!"{key}_{field}"
    let bindings ← addReferences [] (names.zip [.bytes 32, .bytes 32, .uint coinMaximum])
    let values ← names.mapM fun field => do
      let field := mkIdent (Name.mkSimple field)
      wrap (← `(nlexpr| $field:ident))
    pure (bindings, values)
  | _ => throwErrorAt offered "receiveCoin takes an OfferedCoin input or fields(nonce, color, value)"

namespace Frontend.Core.Internal

def plainCoinTerms (env : Bindings) (traces : List (String × LeafTrace)) (values : List (TSyntax `nlexpr)) (source : Syntax) :
    CommandElabM ShieldedCoinTerms := do
  let [nonce, color, value] := values
    | throwErrorAt source "a coin record has three fields: nonce, color and value"
  let field := checkedPlainly {bindings := env, traces := measuredTraces traces}
  let nonce ← field nonce (.bytes 32)
  let color ← field color (.bytes 32)
  let amount ← field value (.uint coinMaximum)
  pure {
    nonce := nonce.term, color := color.term, amount := amount.term
    nonceTrace := nonce.trace.leaf, colorTrace := color.trace.leaf
    amountTrace := amount.trace.leaf}

def leafExpressions (payload : TSyntax `nlleaves) :
    CommandElabM (List (TSyntax `nlexpr)) := do
  let `(nlleaves| fields($values:nlexpr,*)) := payload
    | throwErrorAt payload "expected fields(...)"
  pure values.getElems.toList

def elaborateReceiveCoin (state : EntryEffects) (span guard : TSyntax `term)
    (offered : TSyntax `nlledgervalue) (accepted : TSyntax `nlexpr) (result : TSyntax `ident) :
    CommandElabM EntryEffects := do
  let (bindings, values) ← match offered with
    | `(nlledgervalue| $value:nlexpr) => offeredCoinFields state value pure
    | `(nlledgervalue| $payload:nlleaves) => pure ([], ← leafExpressions payload)
    | _ => throwErrorAt offered "expected an offered coin"
  let coin ← plainCoinTerms (bindings ++ state.env) state.addressTraces values offered
  let state := {state with callerValues := bindings.map (·.2.2) ++ state.callerValues}
  let anyColor ← match (readTree accepted).form with
    | .control (.name name) => do
      if name.getId == `anyColor && state.env.any (·.1 == "anyColor") then
        throwErrorAt name "'anyColor' is also the name of a value. Rename the value"
      pure (name.getId == `anyColor)
    | _ => pure _root_.Bool.false
  let mut state := state
  unless anyColor do
    let expected ← checkedExpression state.env accepted (.bytes 32)
    if mentionsValue state.callerValues expected then
      throwErrorAt accepted "the caller chooses this color, so every color passes. Name a constant, a color from the state or a token of this contract, or write anyColor"
    state := state.pushEffect span guard
      (← `(Noctium.Effect.require $(← bytes32Equal coin.color expected)))
  let (withAddress, self) ← shieldedAddress state span guard
  state := withAddress.pushEffect span guard (← `(Noctium.Effect.shielded
    Noctium.ShieldedAction.receive $(coin.nonce) $(coin.color) $(coin.amount) $self))
  state.bindCoin result coin {owned := _root_.Bool.true} _root_.Bool.true

end Frontend.Core.Internal

private def spendCoin (state : EntryEffects) (span guard self : TSyntax `term)
    (coin : ShieldedCoinTerms) : CommandElabM EntryEffects := do
  pure (state.pushEffect span guard (← `(Noctium.Effect.shielded Noctium.ShieldedAction.input
    $(coin.nonce) $(coin.color) $(coin.amount) $self)))

namespace Frontend.Core.Internal

def elaborateSendCoin (state : EntryEffects) (span guard : TSyntax `term)
    (name : TSyntax `ident) (recipient : TSyntax `nlcoinrecipient) (amount : TSyntax `nlexpr)
    (sent change : TSyntax `ident) : CommandElabM EntryEffects := do
  let whole := match (readTree amount).form with
    | .control (.name field) => field.getId.toString == s!"{name.getId}_value"
    | _ => _root_.Bool.false
  let {term := amount, trace := {leaf := amountTrace, ..}, ..} ←
    checkedPlainly state.plainScope amount (.uint coinMaximum)
  let recipient ← coinRecipient state recipient
  let (state, coin) ← state.takeSpendable name
  let (state, self) ← shieldedAddress state span guard
  let state ← spendCoin state span guard self coin
  let sentCoin : ShieldedCoinTerms :=
    ⟨← `(Noctium.Wire.shieldedOutputNonce $(coin.nonce)), coin.color, amount, .raw,
      coin.colorTrace, amountTrace⟩
  let state ← payCoin state span guard self recipient sent sentCoin
  let rest ← `(Noctium.Expr.usub $(coin.amount) $amount)
  let changeCoin : ShieldedCoinTerms :=
    ⟨← `(Noctium.Wire.shieldedChangeNonce $(coin.nonce)), coin.color, rest, .raw,
      coin.colorTrace, .raw⟩
  let (state, present) ← if whole then
    pure (state, ← `(Noctium.Expr.bool _root_.Bool.false))
  else do
    let present ← `(Noctium.Expr.eq
      (Noctium.Expr.eq $rest (Noctium.Expr.uint $(natTerm coinMaximum) 0))
      (Noctium.Expr.bool _root_.Bool.false))
    pure (← payOwnCoin state span (← guardWithin guard present) self changeCoin, present)
  let presentName := s!"{change.getId}_isSome"
  let state ← state.bindCoin change changeCoin
    {owned := _root_.Bool.true, present := some presentName} _root_.Bool.true
  ensureFresh state.env (mkIdentFrom change (Name.mkSimple presentName))
  pure {state with env := (presentName, .bool, present) :: state.env}

def elaborateMergeCoins (state : EntryEffects) (span guard : TSyntax `term)
    (first second result : TSyntax `ident) : CommandElabM EntryEffects := do
  if first.getId == second.getId then
    throwErrorAt second "a coin cannot be merged with itself"
  let (state, a) ← state.takeSpendable first
  let (state, b) ← state.takeSpendable second
  let state := state.pushEffect span guard
    (← `(Noctium.Effect.require $(← bytes32Equal a.color b.color)))
  let (state, self) ← shieldedAddress state span guard
  let state ← spendCoin state span guard self a
  let state ← spendCoin state span guard self b
  let merged : ShieldedCoinTerms := ⟨← `(Noctium.Wire.shieldedOutputNonce $(a.nonce)), a.color,
    ← `(Noctium.Wire.shieldedMergedAmount $(a.amount) $(b.amount)), .raw,
    a.colorTrace.join b.colorTrace, .raw⟩
  let state ← payOwnCoin state span guard self merged
  state.bindCoin result merged {owned := _root_.Bool.true} _root_.Bool.true

def elaborateMintCoin (state : EntryEffects) (span guard : TSyntax `term)
    (domain amount nonce : TSyntax `nlexpr) (recipient : Option (TSyntax `nlcoinrecipient))
    (result : TSyntax `ident) : CommandElabM EntryEffects := do
  let domainValue ← checkedExpression state.env domain (.bytes 32)
  let {term := amount, trace := {leaf := amountTrace, ..}, ..} ←
    checkedPlainly state.plainScope amount (.uint (2 ^ 64 - 1))
  let {term := nonce, trace := {leaf := nonceTrace, ..}, ..} ←
    checkedPlainly state.plainScope nonce (.bytes 32)
  let recipient ← recipient.mapM fun source => do
    let recipient ← coinRecipient state source
    if recipient.isOwn then
      throwErrorAt source "this is the contract's own address. Use mintCoin, which gives a Coin"
    pure recipient
  let (state, self) ← shieldedAddress state span guard
  let state := state.pushEffect span guard
    (← `(Noctium.Effect.mintShielded $domainValue $amount))
  let selfName := mkIdent (Name.mkSimple (state.usedLocalNames.headD "self"))
  let color ← checkedExpression ((selfName.getId.toString, .bytes 32, self) :: state.env)
    (← `(nlexpr| tokenType($domain, $selfName:ident))) (.bytes 32)
  let coin : ShieldedCoinTerms := ⟨nonce, color,
    ← `(Noctium.Expr.cast (Noctium.Ty.uint $(natTerm coinMaximum)) $amount), nonceTrace, .raw,
    amountTrace⟩
  match recipient with
  | none =>
    let state ← payOwnCoin state span guard self coin
    state.bindCoin result coin {owned := _root_.Bool.true} _root_.Bool.true
  | some recipient => payCoin state span guard self recipient result coin

end Frontend.Core.Internal

end Noctium
