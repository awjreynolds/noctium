import Noctium.Frontend.Core.Records
import Noctium.Frontend.Core.Events
import Noctium.Frontend.Core.Coins

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

namespace Frontend.Core.Internal

def elaborateEffect (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat) (state : EntryEffects)
    (effect : TSyntax `nleffect) : CommandElabM EntryEffects := do
  let optionalHead? : Option (TSyntax `nlpath × TSyntax `ident × TSyntax `ident) :=
    match effect with
    | `(nleffect| headOrDefault $path:nlpath as ($present:ident, $record:ident)) =>
      some (path, present, record)
    | `(nleffect| when $_:nlexpr headOrDefault $path:nlpath as ($present:ident, $record:ident)) =>
      some (path, present, record)
    | _ => none
  if let some (path, present, record) := optionalHead? then
    let guard ← effectGuardTerm state parent effect
    let span ← spanTerm effect
    return ← elaborateListHeadOrDefault schema path present record depth guard span state
  let guard ← effectGuardTerm state parent effect
  let span ← spanTerm effect
  let mut state := {state with
    spans := state.spans.push span
    guards := state.guards.push guard}
  match effect with
  | `(nleffect| $update:nlupdate)
  | `(nleffect| when $_:nlexpr $update:nlupdate) =>
    match update with
    | `(nlupdate| claimContractCall($address:nlexpr, $payload:nlexpr)) => do
      unless state.sites.isEmpty do throwErrorAt update "cannot mix raw claims and typed calls"
      state := {state with rawClaim := _root_.Bool.true}
      let targetInterface ← checkedContractRef state.contractRefBindings (readTree address)
      let (operation, commitment) ← match targetInterface with
        | some interfaceName => do
          let some (form@{callee := .reference, ..}, call) := claimedCommitment (readTree payload)
            | throwErrorAt payload "typed contract references require callCommitment(\"operation\", opening, [arguments], [results])"
          let operation := form.operation.getString
          let methods ← interfaceMethods interfaceName
          let some method := methods.find? (·.operation == operation)
            | throwErrorAt call s!"contract interface '{interfaceName}' has no entry '{operation}'"
          if method.supportsCall && method.argumentGroup?.isSome then
            throwErrorAt payload s!"use {method.recordCall} for one record argument"
          if method.argumentViews.isEmpty && method.resultViews.isEmpty && method.resultFields.length ≤ 1 then
            throwErrorAt payload "use call target.method(arguments) for a typed scalar call"
          if method.argumentViews.isEmpty && method.singleGroup?.isSome then
            throwErrorAt payload s!"bind the grouped result with 'let receipt := call target.{operation}(arguments)'"
          let (_, commitment) ← commitmentHash state.env
            (fun value ty contractRef nominalUInt =>
              checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings
                value.source {type := ty, contractRef, nominalUInt})
            method form call
          pure (operation, ← wrapClaimDisclosures payload commitment)
        | none => do
          if claimsByReference (readTree payload) then
            throwErrorAt payload "interface callCommitment requires a typed contract reference"
          let some (form, _) := claimedCommitment (readTree payload)
            | throwErrorAt payload "two-argument claimContractCall requires callCommitment, optionally wrapped in disclose"
          pure (form.operation.getString, ← checkedExpression state.env payload .native)
      let address ← checkedExpression state.env address (.bytes 32)
      let digest ← natListTerm (EntryPointHash.hash operation)
      let term ← `(Noctium.Effect.claimContractCall $address (Noctium.Expr.bytes32Literal $digest) $commitment)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| claimContractCall($address:nlexpr, $entryPointHash:nlexpr, $commitment:nlexpr)) => do
      unless state.sites.isEmpty do throwErrorAt update "cannot mix raw claims and typed calls"
      state := {state with rawClaim := _root_.Bool.true}
      if (← checkedContractRef state.contractRefBindings (readTree address)).isSome then
        throwErrorAt address "typed contract references require the interface-based claimContractCall form"
      if claimsByReference (readTree commitment) then
        throwErrorAt commitment "interface callCommitment requires a typed contract reference"
      let address ← checkedExpression state.env address (.bytes 32)
      let entryPointHash ← checkedExpression state.env entryPointHash (.bytes 32)
      let commitment ← checkedExpression state.env commitment .native
      let term ← `(Noctium.Effect.claimContractCall $address $entryPointHash $commitment)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| claimShielded($kind:ident, $digest:nlexpr)) => do
      let kind ← match kind.getId.toString with
        | "nullifier" => `(Noctium.ShieldedClaimKind.nullifier)
        | "receive" => `(Noctium.ShieldedClaimKind.receive)
        | "spend" => `(Noctium.ShieldedClaimKind.spend)
        | _ => throwErrorAt kind "expected shielded claim kind nullifier, receive, or spend"
      let digest ← checkedExpression state.env digest (.bytes 32)
      let term ← `(Noctium.Effect.claimShielded $kind $digest)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| mintShielded($domain:nlexpr, $amount:nlexpr)) => do
      let domain ← checkedExpression state.env domain (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint (2 ^ 64 - 1))
      let term ← `(Noctium.Effect.mintShielded $domain $amount)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| mintUnshielded($domain:nlexpr, $amount:nlexpr)) => do
      let domain ← checkedExpression state.env domain (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint (2 ^ 64 - 1))
      let term ← `(Noctium.Effect.mintUnshielded $domain $amount)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| receiveUnshielded($color:nlexpr, $amount:nlexpr)) => do
      let color ← checkedExpression state.env color (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint balanceMaximum)
      let term ← `(Noctium.Effect.incUnshieldedInputs $color $amount
        (Noctium.Expr.bool Bool.true))
      state := {state with terms := state.terms.push term}
    | `(nlupdate| incUnshieldedInputs($color:nlexpr, $amount:nlexpr, $isUnshielded:nlexpr)) => do
      let color ← checkedExpression state.env color (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint balanceMaximum)
      let isUnshielded ← checkedExpression state.env isUnshielded .bool
      let term ← `(Noctium.Effect.incUnshieldedInputs $color $amount $isUnshielded)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| incUnshieldedOutputs($color:nlexpr, $amount:nlexpr, $isUnshielded:nlexpr)) => do
      let color ← checkedExpression state.env color (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint balanceMaximum)
      let isUnshielded ← checkedExpression state.env isUnshielded .bool
      let term ← `(Noctium.Effect.incUnshieldedOutputs $color $amount $isUnshielded)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| claimUnshieldedCoinSpendTo($color:nlexpr, $amount:nlexpr,
        $isUnshielded:nlexpr, $address:nlexpr)) => do
      let color ← checkedExpression state.env color (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint balanceMaximum)
      let isUnshielded ← checkedExpression state.env isUnshielded .bool
      let (isContract, recipient) ← match (readTree address).form with
        | .control (.publicAddress .contract item) => do
          let value := item.source
          requireNominalBytes32Argument state value .contractAddress "contract"
          let recipient ← checkedExpression state.env value (.bytes 32)
          pure (← `(Noctium.Expr.bool Bool.true), recipient)
        | .control (.publicAddress .user item) => do
          let value := item.source
          requireNominalBytes32Argument state value .userAddress "user"
          let recipient ← checkedExpression state.env value (.bytes 32)
          pure (← `(Noctium.Expr.bool Bool.false), recipient)
        | _ => throwErrorAt address
          "claimUnshieldedCoinSpendTo requires publicAddressContract(...) or publicAddressUser(...)"
      let term ← `(Noctium.Effect.claimUnshieldedCoinSpend
        $color $amount $isUnshielded $isContract $recipient)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| claimUnshieldedCoinSpend($color:nlexpr, $amount:nlexpr,
        $isUnshielded:nlexpr, $isContract:nlexpr, $recipient:nlexpr)) => do
      checkUnshieldedRecipientTag state isContract recipient
      let color ← checkedExpression state.env color (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint balanceMaximum)
      let isUnshielded ← checkedExpression state.env isUnshielded .bool
      let isContract ← checkedExpression state.env isContract .bool
      let recipient ← checkedExpression state.env recipient (.bytes 32)
      let term ← `(Noctium.Effect.claimUnshieldedCoinSpend
        $color $amount $isUnshielded $isContract $recipient)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| requireContractCaller($address:nlexpr)) => do
      let address ← checkedExpression state.env address (.bytes 32)
      let term ← `(Noctium.Effect.requireContractCaller $address)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| checkpoint) => do
      state ← state.passCheckpoint update
      state := {state with terms := state.terms.push (← `(Noctium.Effect.checkpoint))}
    | `(nlupdate| emitEvent($event:ident)) => do
      let term ← elaborateEvent state.env event #[]
      state := {state with terms := state.terms.push term}
    | `(nlupdate| emitEvent($event:ident, $fields:nleventfield,*)) => do
      let term ← elaborateEvent state.env event fields.getElems
      state := {state with terms := state.terms.push term}
    | _ => throwErrorAt update "unsupported Noctium update"
  | `(nleffect| assert $value:nlexpr, $_:str) =>
    let scope := {bindings := state.env, nominalUInts := state.nominalUIntBindings}
    let condition := (← checkedIn scope value {type := .bool}).term
    let term ← `(Noctium.Effect.require $condition)
    state := {state with terms := state.terms.push term}
  | `(nleffect| when $_:nlexpr assert $value:nlexpr, $_:str) =>
    let scope := {bindings := state.env, nominalUInts := state.nominalUIntBindings}
    let condition := (← checkedIn scope value {type := .bool}).term
    let term ← `(Noctium.Effect.require $condition)
    state := {state with terms := state.terms.push term}
  | `(nleffect| readCaller as ($presentName:ident, $isContractName:ident, $contractName:ident, $userName:ident))
  | `(nleffect| when $_:nlexpr readCaller as ($presentName:ident, $isContractName:ident, $contractName:ident, $userName:ident)) => do
    let mut names := []
    for (destination, ty) in [(presentName, Ty.bool), (isContractName, .bool),
        (contractName, .bytes 32), (userName, .bytes 32)] do
      let (name, updated) ← freshReadName depth state destination
      state ← bindReadName updated destination.getId.toString name ty
      names := names ++ [stringTerm name]
    let term ← `(Noctium.Effect.readCaller {
      present := $(names[0]!), isContract := $(names[1]!),
      contractAddress := $(names[2]!), userAddress := $(names[3]!)})
    state := {state with terms := state.terms.push term}
    state := addNominalBytes32Binding state contractName.getId.toString .contractAddress
    state := addNominalBytes32Binding state userName.getId.toString .userAddress
    let caller := state.env.filterMap fun (name, _, value) =>
      if name == contractName.getId.toString || name == userName.getId.toString then some value
      else none
    state := {state with callerValues := caller ++ state.callerValues}
  | `(nleffect| tokenBalance($color:nlexpr, $tag:nlexpr) as $destination:ident)
  | `(nleffect| when $_:nlexpr tokenBalance($color:nlexpr, $tag:nlexpr) as $destination:ident) =>
    state ← elaborateTokenBalanceRead state depth destination color tag none
  | `(nleffect| tokenBalanceLt($color:nlexpr, $tag:nlexpr, $limit:nlexpr) as $destination:ident)
  | `(nleffect| when $_:nlexpr tokenBalanceLt($color:nlexpr, $tag:nlexpr, $limit:nlexpr) as $destination:ident) =>
    state ← elaborateTokenBalanceRead state depth destination color tag (some (Bool.true, limit))
  | `(nleffect| tokenBalanceGt($color:nlexpr, $tag:nlexpr, $limit:nlexpr) as $destination:ident)
  | `(nleffect| when $_:nlexpr tokenBalanceGt($color:nlexpr, $tag:nlexpr, $limit:nlexpr) as $destination:ident) =>
    state ← elaborateTokenBalanceRead state depth destination color tag (some (Bool.false, limit))
  | `(nleffect| counterLessThan $path:nlpath against $threshold:nlexpr as $destination:ident)
  | `(nleffect| when $_:nlexpr counterLessThan $path:nlpath against $threshold:nlexpr as $destination:ident) =>
    state ← elaborateCounterLessThan schema path threshold destination depth state
  | `(nleffect| read $path:nlrecordmapkeypath as $destination:ident)
  | `(nleffect| when $_:nlexpr read $path:nlrecordmapkeypath as $destination:ident) => do
    let (storage, parents, payload) ← recordMapPathParts path
    if ← nestedRecordMapCompositeAt schema storage parents state then
      state := ← elaborateRecordMapCompositeRead schema storage parents payload destination depth state
    else
      state := ← elaborateRecordMapRead schema storage parents payload destination depth state
  | `(nleffect| member $path:nlrecordmapkeypath as $destination:ident)
  | `(nleffect| when $_:nlexpr member $path:nlrecordmapkeypath as $destination:ident) => do
    let (storage, parents, payload) ← recordMapPathParts path
    state := ← elaborateRecordMapMember schema storage parents payload destination depth state
  | `(nleffect| insert $path:nlrecordmapkeypath := $values:nlleaves)
  | `(nleffect| when $_:nlexpr insert $path:nlrecordmapkeypath := $values:nlleaves) => do
    let (storage, parents, payload) ← recordMapPathParts path
    state := ← elaborateRecordMapCompositeWrite schema storage parents payload values state
  | `(nleffect| insert $path:nlrecordmapkeypath := $value:nlexpr)
  | `(nleffect| when $_:nlexpr insert $path:nlrecordmapkeypath := $value:nlexpr) => do
    let (storage, parents, payload) ← recordMapPathParts path
    state := ← elaborateRecordMapWrite schema storage parents payload value state
  | `(nleffect| remove $path:nlrecordmapkeypath)
  | `(nleffect| when $_:nlexpr remove $path:nlrecordmapkeypath) => do
    let (storage, parents, payload) ← recordMapPathParts path
    state := ← elaborateRecordMapRemove schema storage parents payload state
  | `(nleffect| insertDefault $path:nlrecordmapkeypath)
  | `(nleffect| when $_:nlexpr insertDefault $path:nlrecordmapkeypath) => do
    let (storage, parents, payload) ← recordMapPathParts path
    state := ← elaborateRecordMapDefault schema storage parents payload state
  | `(nleffect| read $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] as $destination:ident)
  | `(nleffect| when $_:nlexpr read $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] as $destination:ident) =>
    if ← nestedRecordMapCompositeAt schema storage [owner] state then
      state := ← elaborateRecordMapCompositeRead schema storage [owner]
        payload destination depth state
    else
      state := ← elaborateRecordMapRead schema storage [owner] payload destination depth state
  | `(nleffect| read $storage:ident [ $payload:nlleaves ] as $destination:ident)
  | `(nleffect| when $_:nlexpr read $storage:ident [ $payload:nlleaves ] as $destination:ident) =>
    match (← statePathSchema schema storage) with
    | .recordMapComposite .. =>
      state := ← elaborateRecordMapCompositeRead schema storage []
        payload destination depth state
    | _ => state := ← elaborateRecordMapRead schema storage [] payload destination depth state
  | `(nleffect| read $path:nlpath as $destination:ident)
  | `(nleffect| when $_:nlexpr read $path:nlpath as $destination:ident) =>
    state := ← elaborateNamedPathRead schema "read" path destination depth guard state
  | `(nleffect| readSelf as $destination:ident)
  | `(nleffect| when $_:nlexpr readSelf as $destination:ident) => do
    let (readName, updated) ← freshReadName depth state destination
    let term ← `(Noctium.Effect.readContractAddress $(stringTerm readName))
    let updated ← bindReadName {updated with terms := updated.terms.push term}
      destination.getId.toString readName (.bytes 32)
    let address := updated.env.filterMap fun (name, _, value) =>
      if name == destination.getId.toString then some value else none
    state := addNominalBytes32Binding
      {updated with ownAddresses := address ++ updated.ownAddresses}
      destination.getId.toString .contractAddress
  | `(nleffect| mintUnshieldedTo($domain, $amount, $isContract, $recipient) as $destination:ident)
  | `(nleffect| when $_:nlexpr mintUnshieldedTo($domain, $amount, $isContract, $recipient) as $destination:ident) =>
    state := ← elaborateUnshieldedMintTo state domain amount isContract recipient destination guard span
  | `(nleffect| member $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] as $destination:ident)
  | `(nleffect| when $_:nlexpr member $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] as $destination:ident) => do
    if ← nestedRecordMapAt schema storage [owner] state then
      state ← elaborateRecordMapMember schema storage [owner] payload destination depth state
    else
      state ← elaborateNestedRecordSetMember schema storage owner payload destination depth state
  | `(nleffect| member $storage:ident [ $payload:nlleaves ] as $destination:ident)
  | `(nleffect| when $_:nlexpr member $storage:ident [ $payload:nlleaves ] as $destination:ident) =>
    match (← statePathSchema schema storage) with
    | .recordMapKey .. | .recordMapComposite .. =>
      state := ← elaborateRecordMapMember schema storage [] payload destination depth state
    | _ => state := ← elaborateRecordSetMember schema storage payload destination depth state
  | `(nleffect| member $path:nlpath as $destination:ident)
  | `(nleffect| when $_:nlexpr member $path:nlpath as $destination:ident) =>
    state := ← elaborateNamedPathRead schema "member" path destination depth guard state
  | `(nleffect| blockTimeBefore($deadline) as $destination:ident)
  | `(nleffect| when $_:nlexpr blockTimeBefore($deadline) as $destination:ident) =>
    state := ← elaborateBlockTimeRead state depth destination Bool.true deadline
  | `(nleffect| blockTimeAfter($deadline) as $destination:ident)
  | `(nleffect| when $_:nlexpr blockTimeAfter($deadline) as $destination:ident) =>
    state := ← elaborateBlockTimeRead state depth destination Bool.false deadline
  | `(nleffect| blockTimeAtOrAfter($deadline) as $destination:ident)
  | `(nleffect| when $_:nlexpr blockTimeAtOrAfter($deadline) as $destination:ident) =>
    state := ← elaborateBlockTimeRead state depth destination Bool.true deadline (some guard)
  | `(nleffect| blockTimeAtOrBefore($deadline) as $destination:ident)
  | `(nleffect| when $_:nlexpr blockTimeAtOrBefore($deadline) as $destination:ident) =>
    state := ← elaborateBlockTimeRead state depth destination Bool.false deadline (some guard)
  | `(nleffect| checkRoot $path:nlpath against $expected:nlexpr as $destination:ident)
  | `(nleffect| when $_:nlexpr checkRoot $path:nlpath against $expected:nlexpr as $destination:ident) => do
    let (storage, keys, _, _, nested) ← lowerMerkleTreePath schema state.env path
    let loweredExpected ← checkedExpression state.env expected .native
    let (readName, updated) ← freshReadName depth state destination
    let term ← if nested then
      `(Noctium.Effect.merkleTreeCheckRootAt
        $(stringTerm storage.getId.toString) $keys $loweredExpected $(stringTerm readName))
    else
      `(Noctium.Effect.merkleTreeCheckRoot
        $(stringTerm storage.getId.toString) $loweredExpected $(stringTerm readName))
    state := ← bindReadName {updated with terms := updated.terms.push term}
      destination.getId.toString readName .bool
  | `(nleffect| $operation:ident $path:nlpath as $destination:ident)
  | `(nleffect| when $_:nlexpr $operation:ident $path:nlpath as $destination:ident) =>
    state := ← elaborateNamedPathRead schema operation.getId.toString path destination depth guard state
  | `(nleffect| write $storage:ident := $value:nlexpr)
  | `(nleffect| when $_:nlexpr write $storage:ident := $value:nlexpr) => do
    let name := storage.getId.toString
    if schema.lookup name == some (.tree .counter) then
      throwErrorAt storage s!"'write' needs a cell. '{name}' is a counter.\nhelp: Use 'increment {name} by 1', 'decrement {name} by 1' or 'reset {name}'."
    if schema.lookup name == some .opaqueString then
      throwErrorAt storage (sealedTextMessage storage.getId)
    let some (.cell ty) := schema.lookup name
      | throwErrorAt storage "write requires a declared state cell"
    let nominalUInt := state.nominalUIntCells.lookup storage.getId.toString
    let nominalField := state.nominalFieldCells.lookup storage.getId.toString
    let contractRef := state.contractRefState.lookup storage.getId.toString
    let loweredValue ← checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings value
      {type := ty, nominalUInt, nominalField, contractRef} state.nominalFieldBindings
    let term ← `(Noctium.Effect.writeCell
      $(stringTerm storage.getId.toString) $(← tyTerm ty) $loweredValue)
    state := {state with terms := state.terms.push term}
  | `(nleffect| insertHash $path:nlpath := $hash:nlexpr)
  | `(nleffect| when $_:nlexpr insertHash $path:nlpath := $hash:nlexpr) => do
    let (storage, keys, _, _, nested) ← lowerMerkleTreePath schema state.env path
    let hash ← checkedExpression state.env hash (.bytes 32)
    let term ← merkleWriteTerm storage keys hash nested none
    state := {state with terms := state.terms.push term}
  | `(nleffect| insertHashIndex $path:nlpath at $index:nlexpr := $hash:nlexpr)
  | `(nleffect| when $_:nlexpr insertHashIndex $path:nlpath at $index:nlexpr := $hash:nlexpr) => do
    let (storage, keys, _, _, nested) ← lowerMerkleTreePath schema state.env path
    let index ← checkedExpression state.env index (.uint (2 ^ 64 - 1))
    let hash ← checkedExpression state.env hash (.bytes 32)
    let term ← merkleWriteTerm storage keys hash nested (some index)
    state := {state with terms := state.terms.push term}
  | `(nleffect| insertField $path:nlpath := $leaf:nlexpr)
  | `(nleffect| when $_:nlexpr insertField $path:nlpath := $leaf:nlexpr) => do
    let payload ← `(nlledgervalue| $leaf:nlexpr)
    state := ← elaborateTypedMerkleWrite schema path (some payload) none Bool.true state
  | `(nleffect| insertFieldIndex $path:nlpath at $index:nlexpr := $leaf:nlexpr)
  | `(nleffect| when $_:nlexpr insertFieldIndex $path:nlpath at $index:nlexpr := $leaf:nlexpr) => do
    let payload ← `(nlledgervalue| $leaf:nlexpr)
    state := ← elaborateTypedMerkleWrite schema path (some payload) (some index) Bool.true state
  | `(nleffect| insertLeaf $path:nlpath := $leaf:nlledgervalue)
  | `(nleffect| when $_:nlexpr insertLeaf $path:nlpath := $leaf:nlledgervalue) =>
    state := ← elaborateTypedMerkleWrite schema path (some leaf) none Bool.false state
  | `(nleffect| insertLeafIndex $path:nlpath at $index:nlexpr := $leaf:nlledgervalue)
  | `(nleffect| when $_:nlexpr insertLeafIndex $path:nlpath at $index:nlexpr := $leaf:nlledgervalue) =>
    state := ← elaborateTypedMerkleWrite schema path (some leaf) (some index) Bool.false state
  | `(nleffect| insertLeafDefault $path:nlpath at $index:nlexpr)
  | `(nleffect| when $_:nlexpr insertLeafDefault $path:nlpath at $index:nlexpr) =>
    state := ← elaborateTypedMerkleWrite schema path none (some index) Bool.false state
  | `(nleffect| insert $storage:ident [ $payload:nlleaves ] := $value:nlexpr)
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $payload:nlleaves ] := $value:nlexpr) =>
    state := ← elaborateRecordMapWrite schema storage [] payload value state
  | `(nleffect| insert $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] := $valuePayload:nlleaves)
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] := $valuePayload:nlleaves) =>
    state := ← elaborateRecordMapCompositeWrite schema storage [owner]
      payload valuePayload state
  | `(nleffect| insert $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] := $value:nlexpr)
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] := $value:nlexpr) =>
    state := ← elaborateRecordMapWrite schema storage [owner] payload value state
  | `(nleffect| insert $storage:ident [ $payload:nlleaves ] := $valuePayload:nlleaves)
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $payload:nlleaves ] := $valuePayload:nlleaves) =>
    state := ← elaborateRecordMapCompositeWrite schema storage []
      payload valuePayload state
  | `(nleffect| insert $storage:ident [ $key:nlexpr ] := $value:nlexpr)
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $key:nlexpr ] := $value:nlexpr) => do
    let term ← match schema.lookup storage.getId.toString with
      | some (.map keyTy valueTy) => do
        let loweredKey ← checkedRootMapKey state storage key keyTy
        let loweredValue ← checkedMapValue state storage value valueTy
        `(Noctium.Effect.writeMap
          $(stringTerm storage.getId.toString) $(← tyTerm keyTy) $(← tyTerm valueTy)
          $loweredKey $loweredValue)
      | some (.tree _) => do
        let treeSchema ← treeStateSchema schema storage
        let (path, selected) ← lowerTreePath state.env treeSchema [key]
        let valueTy ← match selected with
          | .scalar .opaqueBytes => pure .opaqueBytes
          | .scalar .opaqueString => pure .opaqueString
          | _ => throwErrorAt storage "single-key tree insertion supports only OpaqueBytes or OpaqueString leaves"
        let loweredValue ← checkedExpression state.env value valueTy
        let keys ← pathKeysTerm path
        `(Noctium.Effect.insertPath $(stringTerm storage.getId.toString) $keys
          $(← tyTerm valueTy) $loweredValue)
      | _ => throwErrorAt storage (mapError schema storage "insert requires a declared state map or opaque-value tree")
    state := {state with terms := state.terms.push term}
  | `(nleffect| insert $path:nlpath := $payload:nlleaves) => do
    let (storage, keys) ← sourcePathParts path
    state ← elaborateCompositePathWrite schema storage keys payload state
  | `(nleffect| insert $storage:ident [$owner:nlexpr] := emptyMap) => do
    let schema ← treeStateSchema schema storage
    let (path, result) ← lowerMapPath state storage schema [owner]
    unless result.isCollection do throwErrorAt effect "emptyMap assignment must select a map or Set value"
    let keys ← pathKeysTerm path
    let term ← `(Noctium.Effect.emptyMapPath $(stringTerm storage.getId.toString) $keys)
    state := {state with terms := state.terms.push term}
  | `(nleffect| insert $storage:ident [ $key:nlexpr ] := $payload:nlleaves)
  | `(nleffect| write $storage:ident [ $key:nlexpr ] := $payload:nlleaves) => do
    state ← elaborateCompositePathWrite schema storage [key] payload state
  | `(nleffect| write $storage:ident := $payload:nlleaves) => do
    state ← elaborateCompositePathWrite schema storage [] payload state
  | `(nleffect| insert $storage:ident [ $owner:nlexpr ] [ $spender:nlexpr ] := $payload:nlleaves)
  | `(nleffect| write $storage:ident [ $owner:nlexpr ] [ $spender:nlexpr ] := $payload:nlleaves) => do
    state ← elaborateCompositePathWrite schema storage [owner, spender] payload state
  | `(nleffect| insert $storage:ident [$owner:nlexpr] [$spender:nlexpr] := $value:nlexpr)
  | `(nleffect| write $storage:ident [$owner:nlexpr] [$spender:nlexpr] := $value:nlexpr) => do
    let schema ← treeStateSchema schema storage
    let (path, result) ← lowerMapPath state storage schema [owner, spender]
    let .scalar ty := result | throwErrorAt effect "nested scalar write must select a scalar value"
    let loweredValue ← checkedMapValue state storage value ty
    let keys ← pathKeysTerm path
    let term ← if effect.raw[0].getAtomVal == "insert" then
      `(Noctium.Effect.insertPath $(stringTerm storage.getId.toString) $keys $(← tyTerm ty) $loweredValue)
      else `(Noctium.Effect.writePath $(stringTerm storage.getId.toString) $keys $(← tyTerm ty) $loweredValue)
    state := {state with terms := state.terms.push term}
  | `(nleffect| insert $storage:ident [$first:nlexpr] [$second:nlexpr] [$third:nlexpr] := $value:nlexpr) => do
    let schema ← treeStateSchema schema storage
    let (path, result) ← lowerMapPath state storage schema [first, second, third]
    let .scalar .opaqueString := result
      | throwErrorAt effect "three-key insert must select an OpaqueString value"
    let loweredValue ← checkedMapValue state storage value .opaqueString
    let keys ← pathKeysTerm path
    let term ← `(Noctium.Effect.insertPath
      $(stringTerm storage.getId.toString) $keys
      $(← tyTerm .opaqueString) $loweredValue)
    state := {state with terms := state.terms.push term}
  | `(nleffect| $operation:ident $path:nlpath to $threshold:nlexpr)
  | `(nleffect| when $_:nlexpr $operation:ident $path:nlpath to $threshold:nlexpr) => do
    let bound ← match operation.getId.toString with
      | "raise" => `(Noctium.CounterBound.raiseTo)
      | "lower" => `(Noctium.CounterBound.lowerTo)
      | _ => throwErrorAt operation "expected raise or lower"
    state := ← elaborateCounterBound schema path bound threshold state
  | `(nleffect| increment $path:nlpath by $amount:nlexpr)
  | `(nleffect| when $_:nlexpr increment $path:nlpath by $amount:nlexpr) =>
    state := ← elaborateCounterAdjust schema path Bool.false amount state
  | `(nleffect| decrement $path:nlpath by $amount:nlexpr)
  | `(nleffect| when $_:nlexpr decrement $path:nlpath by $amount:nlexpr) =>
    state := ← elaborateCounterAdjust schema path Bool.true amount state
  | `(nleffect| pushFront $path:nlpath := $payload:nlledgervalue)
  | `(nleffect| when $_:nlexpr pushFront $path:nlpath := $payload:nlledgervalue) =>
    state := ← elaborateListPushFront schema path payload state
  | `(nleffect| popFront $path:nlpath)
  | `(nleffect| when $_:nlexpr popFront $path:nlpath) =>
    state := ← elaborateListPopFront schema path state
  | `(nleffect| remove $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ])
  | `(nleffect| when $_:nlexpr remove $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ]) => do
    if ← nestedRecordMapAt schema storage [owner] state then
      state ← elaborateRecordMapRemove schema storage [owner] payload state
    else
      state ← elaborateNestedRecordSetMutation schema storage owner payload Bool.false state
  | `(nleffect| remove $storage:ident [ $payload:nlleaves ])
  | `(nleffect| when $_:nlexpr remove $storage:ident [ $payload:nlleaves ]) =>
    match (← statePathSchema schema storage) with
    | .recordMapKey .. | .recordMapComposite .. => state := ← elaborateRecordMapRemove schema storage [] payload state
    | _ => state := ← elaborateRecordSetMutation schema storage payload Bool.false state
  | `(nleffect| remove $path:nlpath)
  | `(nleffect| when $_:nlexpr remove $path:nlpath) =>
    state := ← elaborateMapRemove schema path state
  | `(nleffect| insert $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ])
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ]) => do
    if ← nestedRecordMapAt schema storage [owner] state then
      throwErrorAt storage "record-key Map insert requires a value"
    else
      state ← elaborateNestedRecordSetMutation schema storage owner payload Bool.true state
  | `(nleffect| insert $storage:ident [ $payload:nlleaves ])
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $payload:nlleaves ]) =>
    match (← statePathSchema schema storage) with
    | .recordMapKey .. | .recordMapComposite .. => throwErrorAt storage "record-key Map insert requires a value"
    | _ => state := ← elaborateRecordSetMutation schema storage payload Bool.true state
  | `(nleffect| insert $path:nlpath keepingNumber)
  | `(nleffect| when $_:nlexpr insert $path:nlpath keepingNumber) =>
    state := ← elaborateSetInsert schema path state Bool.true
  | `(nleffect| insert $path:nlpath)
  | `(nleffect| when $_:nlexpr insert $path:nlpath) =>
    state := ← elaborateSetInsert schema path state
  | `(nleffect| insertDefault $path:nlpath)
  | `(nleffect| when $_:nlexpr insertDefault $path:nlpath) =>
    state := ← elaborateMapDefault schema path state
  | `(nleffect| insertDefault $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ])
  | `(nleffect| when $_:nlexpr insertDefault $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ]) =>
    state := ← elaborateRecordMapDefault schema storage [owner] payload state
  | `(nleffect| insertDefault $storage:ident [ $payload:nlleaves ])
  | `(nleffect| when $_:nlexpr insertDefault $storage:ident [ $payload:nlleaves ]) =>
    state := ← elaborateRecordMapDefault schema storage [] payload state
  | `(nleffect| reset $path:nlpath)
  | `(nleffect| when $_:nlexpr reset $path:nlpath) =>
    state := ← elaborateReset schema path state
  | `(nleffect| resetHistory $path:nlpath)
  | `(nleffect| when $_:nlexpr resetHistory $path:nlpath) => do
    let (storage, keys, _, historic, nested) ← lowerMerkleTreePath schema state.env path
    unless historic do throwErrorAt path "resetHistory requires a declared HistoricMerkleTree"
    let term ← if nested then
      `(Noctium.Effect.merkleTreeResetHistoryAt
        $(stringTerm storage.getId.toString) $keys)
    else
      `(Noctium.Effect.merkleTreeResetHistory $(stringTerm storage.getId.toString))
    state := {state with terms := state.terms.push term}
  | `(nleffect| assert missing($storage:ident [ $key:nlexpr ]), $_:str) => do
    if depth > 0 then throwErrorAt effect "missing queries inside if/else blocks are unsupported"
    let some (.map keyTy _) := schema.lookup storage.getId.toString
      | throwErrorAt storage (mapError schema storage "missing requires a declared state map")
    let loweredKey ← checkedRootMapKey state storage key keyTy
    let term ← `(Noctium.Effect.requireAbsent
      $(stringTerm storage.getId.toString) $(← tyTerm keyTy) $loweredKey)
    state := {state with terms := state.terms.push term}
  | _ => throwErrorAt effect "unsupported Noctium state effect"
  pure state

end Frontend.Core.Internal

end Noctium
