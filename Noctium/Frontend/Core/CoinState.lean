import Noctium.Frontend.Core.Effects

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

private structure CoinStore where
  storage : TSyntax `ident
  condition : Option (TSyntax `nlexpr) := none
  value : TSyntax `nlexpr
  plain : TSyntax `nlleaves → CommandElabM (TSyntax `nleffect)
  usedKey : Option (TSyntax `ident → CommandElabM (TSyntax `nleffect)) := none

private partial def indexedPath (storage : TSyntax `ident) (keys : List (TSyntax `nlexpr)) :
    CommandElabM (TSyntax `nlpath) := do
  let mut path ← `(nlpath| $storage:ident)
  for key in keys do path ← `(nlpath| $path:nlpath [$key:nlexpr])
  pure path

private def keyedCoinStore (storage : TSyntax `ident) (keys : List (TSyntax `nlexpr))
    (condition : Option (TSyntax `nlexpr)) (value : TSyntax `nlexpr) : CommandElabM CoinStore := do
  let path ← indexedPath storage keys
  pure {
    storage, condition, value,
    plain := fun payload => `(nleffect| insert $path:nlpath := $payload:nlleaves),
    usedKey := some fun name => `(nleffect| member $path:nlpath as $name:ident)}

private def coinStore? (effect : TSyntax `nleffect) : CommandElabM (Option CoinStore) := do
  match effect with
  | `(nleffect| write $storage:ident := $value:nlexpr) => pure (some {
      storage, value,
      plain := fun payload => `(nleffect| write $storage:ident := $payload:nlleaves)})
  | `(nleffect| when $condition:nlexpr write $storage:ident := $value:nlexpr) =>
    pure (some {
      storage, value, condition := some condition,
      plain := fun payload => `(nleffect| write $storage:ident := $payload:nlleaves)})
  | `(nleffect| pushFront $path:nlpath := $value:nlexpr) => do
    pure (some {
      storage := (← sourcePathParts path).1, value,
      plain := fun payload => `(nleffect| pushFront $path:nlpath := $payload:nlleaves)})
  | `(nleffect| when $condition:nlexpr pushFront $path:nlpath := $value:nlexpr) => do
    pure (some {
      storage := (← sourcePathParts path).1, value, condition := some condition,
      plain := fun payload => `(nleffect| pushFront $path:nlpath := $payload:nlleaves)})
  | `(nleffect| insert $storage:ident [$key:nlexpr] := $value:nlexpr) =>
    pure (some (← keyedCoinStore storage [key] none value))
  | `(nleffect| when $condition:nlexpr insert $storage:ident [$key:nlexpr] := $value:nlexpr) =>
    pure (some (← keyedCoinStore storage [key] (some condition) value))
  | `(nleffect| insert $storage:ident [$first:nlexpr] [$second:nlexpr] := $value:nlexpr) =>
    pure (some (← keyedCoinStore storage [first, second] none value))
  | `(nleffect| insert $storage:ident [$first:nlexpr] [$second:nlexpr] [$third:nlexpr] := $value:nlexpr) =>
    pure (some (← keyedCoinStore storage [first, second, third] none value))
  | `(nleffect| insert $path:nlpath := $value:nlexpr) => do
    let (storage, keys) ← sourcePathParts path
    pure (some (← keyedCoinStore storage keys none value))
  | `(nleffect| insert $storage:ident [$key:nlleaves] := $value:nlexpr) => pure (some {
      storage, value,
      plain := fun payload => `(nleffect| insert $storage:ident [$key:nlleaves] := $payload:nlleaves),
      usedKey := some fun name => `(nleffect| member $storage:ident [$key:nlleaves] as $name:ident)})
  | `(nleffect| insert $storage:ident [$owner:nlexpr] [$key:nlleaves] := $value:nlexpr) =>
    pure (some {
      storage, value,
      plain := fun payload =>
        `(nleffect| insert $storage:ident [$owner:nlexpr] [$key:nlleaves] := $payload:nlleaves),
      usedKey := some fun name =>
        `(nleffect| member $storage:ident [$owner:nlexpr] [$key:nlleaves] as $name:ident)})
  | `(nleffect| insert $path:nlrecordmapkeypath := $value:nlexpr) => do
    pure (some {
      storage := (← recordMapPathParts path).1, value,
      plain := fun payload => `(nleffect| insert $path:nlrecordmapkeypath := $payload:nlleaves),
      usedKey := some fun name => `(nleffect| member $path:nlrecordmapkeypath as $name:ident)})
  | _ => pure none

private def requireUnusedKey (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat) (state : EntryEffects)
    (usedKey : TSyntax `ident → CommandElabM (TSyntax `nleffect)) : CommandElabM EntryEffects := do
  let (used, nextLocal) := chooseBranchLocalName state.env state.usedLocalNames state.nextLocal
    "noctium_coin_key_"
  let state := {state with nextLocal, usedLocalNames := used :: state.usedLocalNames}
  let name := mkIdent (Name.mkSimple used)
  let state ← elaborateEffect schema parent depth state (← usedKey name)
  elaborateEffect schema parent depth state (← `(nleffect| assert $name:ident == false, "coin key already used"))

private def elaborateCoinStore (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat) (state : EntryEffects)
    (effect : TSyntax `nleffect) (store : CoinStore) : CommandElabM EntryEffects := do
  let .control (.name name) := (readTree store.value).form
    | throwErrorAt store.value "'{store.storage.getId}' stores a Coin. Give the name of a coin that the contract holds"
  let (state, _) ← state.takeCoin name store.condition
  let parent ← match ← effectGuardTerm state parent effect with
    | `(term| none) => pure none
    | `(term| some $condition) => pure (some condition)
    | _ => throwErrorAt effect "invalid coin storage guard"
  let state ← match store.usedKey with
    | some usedKey => requireUnusedKey schema parent depth state usedKey
    | none => pure state
  elaborateEffect schema parent depth state (← store.plain (← coinPayload name.getId.toString))

private inductive CoinSetOperation where
  | insert
  | remove
  | member (destination : TSyntax `ident)

private def coinSetOperation? (effect : TSyntax `nleffect) :
    Option (TSyntax `nlpath × CoinSetOperation) :=
  match effect with
  | `(nleffect| insert $path:nlpath)
  | `(nleffect| when $_:nlexpr insert $path:nlpath) => some (path, .insert)
  | `(nleffect| remove $path:nlpath)
  | `(nleffect| when $_:nlexpr remove $path:nlpath) => some (path, .remove)
  | `(nleffect| member $path:nlpath as $destination:ident)
  | `(nleffect| when $_:nlexpr member $path:nlpath as $destination:ident) =>
    some (path, .member destination)
  | _ => none

private def elaborateCoinSet (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat) (state : EntryEffects)
    (effect : TSyntax `nleffect) (path : TSyntax `nlpath) (operation : CoinSetOperation) :
    CommandElabM (Option EntryEffects) := do
  let (storage, keys) ← sourcePathParts path
  let some last := keys.getLast? | return none
  let parents := keys.dropLast
  let selected ← lowerTreePath state.env (← treeStateSchema schema storage) parents
  let .recordSet .. := selected.2 | return none
  let .control (.name name) := (readTree last).form
    | throwErrorAt last "a member of '{storage.getId}' is a Coin. Give the name of a coin that the contract holds"
  let (used, _) ← state.takeCoin name (← whenCondition? effect)
  let guard ← effectGuardTerm state parent effect
  let kept := match operation with
    | .insert => used
    | .remove | .member _ => state
  let state := {kept with
    spans := kept.spans.push (← spanTerm effect)
    guards := kept.guards.push guard}
  let (keyTerms, _, values) ←
    recordSetKeyValuesAt schema storage parents (← coinPayload name.getId.toString) state
  let storage := stringTerm storage.getId.toString
  match operation with
  | .insert =>
    let term ← `(Noctium.Effect.setInsertRecord $storage $keyTerms $values)
    pure (some {state with terms := state.terms.push term})
  | .remove =>
    let term ← `(Noctium.Effect.removeRecordSet $storage $keyTerms $values)
    pure (some {state with terms := state.terms.push term})
  | .member destination =>
    let (readName, updated) ← freshReadName depth state destination
    let term ← `(Noctium.Effect.memberRecordSet $storage $(stringTerm readName) $keyTerms $values)
    some <$> bindReadName {updated with terms := updated.terms.push term}
      destination.getId.toString readName .bool

private def coinRead? (effect : TSyntax `nleffect) :
    CommandElabM (Option (TSyntax `ident × TSyntax `ident × Option String)) := do
  match effect with
  | `(nleffect| read $path:nlpath as $name:ident) =>
    pure (some ((← sourcePathParts path).1, name, none))
  | `(nleffect| read $storage:ident [$_:nlleaves] as $name:ident)
  | `(nleffect| read $storage:ident [$_:nlexpr] [$_:nlleaves] as $name:ident) =>
    pure (some (storage, name, none))
  | `(nleffect| read $path:nlrecordmapkeypath as $name:ident) => do
    pure (some ((← recordMapPathParts path).1, name, none))
  | `(nleffect| headOrDefault $path:nlpath as ($present:ident, $name:ident)) => do
    pure (some ((← sourcePathParts path).1, name, some present.getId.toString))
  | `(nleffect| $operation:ident $path:nlpath as $name:ident) => do
    if operation.getId == `head then pure (some ((← sourcePathParts path).1, name, none))
    else pure none
  | _ => pure none

private def keepsCoinType (effect : TSyntax `nleffect) : _root_.Bool :=
  match effect with
  | `(nleffect| remove $_:nlpath) | `(nleffect| when $_:nlexpr remove $_:nlpath)
  | `(nleffect| remove $_:ident [$_:nlleaves])
  | `(nleffect| when $_:nlexpr remove $_:ident [$_:nlleaves])
  | `(nleffect| remove $_:ident [$_:nlexpr] [$_:nlleaves])
  | `(nleffect| when $_:nlexpr remove $_:ident [$_:nlexpr] [$_:nlleaves])
  | `(nleffect| remove $_:nlrecordmapkeypath)
  | `(nleffect| when $_:nlexpr remove $_:nlrecordmapkeypath)
  | `(nleffect| member $_:nlpath as $_:ident)
  | `(nleffect| when $_:nlexpr member $_:nlpath as $_:ident)
  | `(nleffect| member $_:ident [$_:nlleaves] as $_:ident)
  | `(nleffect| when $_:nlexpr member $_:ident [$_:nlleaves] as $_:ident)
  | `(nleffect| member $_:ident [$_:nlexpr] [$_:nlleaves] as $_:ident)
  | `(nleffect| when $_:nlexpr member $_:ident [$_:nlexpr] [$_:nlleaves] as $_:ident)
  | `(nleffect| member $_:nlrecordmapkeypath as $_:ident)
  | `(nleffect| when $_:nlexpr member $_:nlrecordmapkeypath as $_:ident)
  | `(nleffect| popFront $_:nlpath) | `(nleffect| when $_:nlexpr popFront $_:nlpath)
  | `(nleffect| reset $_:nlpath) | `(nleffect| when $_:nlexpr reset $_:nlpath) => _root_.Bool.true
  | `(nleffect| $operation:ident $_:nlpath as $_:ident)
  | `(nleffect| when $_:nlexpr $operation:ident $_:nlpath as $_:ident) => operation.getId != `head
  | _ => _root_.Bool.false

private def elaborateCoinState (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat) (state : EntryEffects)
    (effect : TSyntax `nleffect) : CommandElabM EntryEffects := do
  let storesCoins := fun (storage : TSyntax `ident) =>
    state.coinState.contains storage.getId.toString
  if let some store ← coinStore? effect then
    if storesCoins store.storage then
      return ← elaborateCoinStore schema parent depth state effect store
  if let some (path, operation) := coinSetOperation? effect then
    if storesCoins (← sourcePathParts path).1 then
      if let some updated ← elaborateCoinSet schema parent depth state effect path operation then
        return updated
  match effect with
  | `(nleffect| insert $storage:ident [$owner:nlexpr] := emptyMap) =>
    if storesCoins storage then
      let state ← requireUnusedKey schema parent depth state fun name =>
        `(nleffect| member $storage:ident [$owner:nlexpr] as $name:ident)
      return ← elaborateEffect schema parent depth state effect
  | _ => pure ()
  if let some (storage, name, present) ← coinRead? effect then
    if storesCoins storage then
      let state ← state.addCoin name {owned := _root_.Bool.true, present} _root_.Bool.false
      return ← elaborateEffect schema parent depth state effect
  if !keepsCoinType effect && (syntaxIdentifiers effect.raw).any state.coinState.contains then
    throwErrorAt effect "a Coin state supports insert, write, pushFront, read, head, member, remove, popFront, reset and size tests. Read a coin under a condition inside `if`"
  elaborateEffect schema parent depth state effect

namespace Frontend.Core.Internal

def elaborateEntryEffect (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat) (state : EntryEffects)
    (effect : TSyntax `nleffect) : CommandElabM EntryEffects := do
  let guard ← match parent with
    | none => `(none)
    | some condition => `(some $condition)
  let span ← spanTerm effect
  match effect with
  | `(nleffect| receiveCoin($offered:nlledgervalue, $color:nlexpr) as $result:ident) =>
    elaborateReceiveCoin state span guard offered color result
  | `(nleffect| sendCoin($coin:ident, $recipient:nlcoinrecipient, $amount:nlexpr)
      as ($sent:ident, $change:ident)) =>
    elaborateSendCoin state span guard coin recipient amount sent change
  | `(nleffect| mergeCoins($first:ident, $second:ident) as $result:ident) =>
    elaborateMergeCoins state span guard first second result
  | `(nleffect| mintCoin($domain:nlexpr, $amount:nlexpr, $nonce:nlexpr) as $result:ident) =>
    elaborateMintCoin state span guard domain amount nonce none result
  | `(nleffect| mintCoinTo($domain:nlexpr, $amount:nlexpr, $nonce:nlexpr,
      $recipient:nlcoinrecipient) as $result:ident) =>
    elaborateMintCoin state span guard domain amount nonce (some recipient) result
  | `(nleffect| knownCoin($record:nlleaves) as $result:ident) =>
    state.bindCoin result (← plainCoinTerms state.env state.addressTraces (← leafExpressions record) record)
      {owned := _root_.Bool.true} _root_.Bool.false
  | `(nleffect| $word:ident $coin:ident) =>
    unless word.getId == `discard do throwErrorAt word "unknown statement '{word.getId}'"
    let key := coin.getId.toString
    let some binding := state.coins.lookup key | throwErrorAt coin "'{key}' is not a Coin"
    let coins := (key, {binding with discarded := _root_.Bool.true}) ::
      state.coins.filter (·.1 != key)
    pure {state.dropUnused key with coins}
  | _ => elaborateCoinState schema parent depth state effect

end Frontend.Core.Internal

end Noctium
