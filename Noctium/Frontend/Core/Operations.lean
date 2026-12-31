import Noctium.Frontend.Core.MerkleLeaves

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

namespace Frontend.Core.Internal

def chooseBranchLocalName (env : Bindings) (used : List String) (next : Nat)
    (namePrefix : String := "noctium_if_local_") :
    String × Nat := Id.run do
  let mut candidateIndex := next
  let mut candidate := s!"{namePrefix}{candidateIndex}"
  while env.any (fun binding => binding.1 == candidate) || used.contains candidate do
    candidateIndex := candidateIndex + 1
    candidate := s!"{namePrefix}{candidateIndex}"
  return (candidate, candidateIndex + 1)

def freshReadName (depth : Nat) (state : EntryEffects) (destination : TSyntax `ident) :
    CommandElabM (String × EntryEffects) := do
  ensureFresh state.env destination
  let sourceName := destination.getId.toString
  if depth == 0 then return (sourceName, state)
  let (internalName, nextLocal) :=
    chooseBranchLocalName state.env state.usedLocalNames state.nextLocal
  return (internalName, {state with nextLocal, usedLocalNames := internalName :: state.usedLocalNames})

def bindReadName (state : EntryEffects) (sourceName internalName : String) (ty : Ty) :
    CommandElabM EntryEffects := do
  let env ← if sourceName == internalName then addReferences state.env [(sourceName, ty)]
    else addReferenceAs state.env sourceName internalName ty
  pure {state with env}

def bindLedgerRecordFields (state : EntryEffects) (destination : TSyntax `ident)
    (depth : Nat) (fields : List (String × Ty))
    (fieldTypes : List (String × CircuitSourceType) := []) :
    CommandElabM (EntryEffects × TSyntax `term) := do
  let mut updated := state
  let mut destinations := #[]
  for (field, ty) in fields do
    let sourceName := s!"{destination.getId}_{field}"
    if updated.env.any (fun binding => binding.1 == sourceName) then
      throwErrorAt destination s!"duplicate ledger record read field {sourceName}"
    let internalName ← if depth == 0 then pure sourceName else do
      let (candidate, nextLocal) := chooseBranchLocalName updated.env
        updated.usedLocalNames updated.nextLocal
      updated := {updated with nextLocal, usedLocalNames := candidate :: updated.usedLocalNames}
      pure candidate
    updated ← bindReadName updated sourceName internalName ty
    let sourceType := fieldTypes.lookup field
    let contractRefBindings := bindContractRef updated.contractRefBindings sourceName
      (sourceType.bind (·.contractRef))
    let nominalUIntBindings := bindCircuitNominal updated.nominalUIntBindings sourceName
      (sourceType.bind (·.nominalUInt))
    let nominalFieldBindings := (sourceName, sourceType.bind (·.nominalField)) ::
      updated.nominalFieldBindings.filter (·.1 != sourceName)
    updated := {updated with contractRefBindings, nominalUIntBindings, nominalFieldBindings}
    destinations := destinations.push (← `(($(stringTerm internalName), $(← tyTerm ty))))
  pure (updated, ← `(([$destinations,*] : List (String × Noctium.Ty))))

def elaborateTokenBalanceRead (state : EntryEffects) (depth : Nat)
    (destination : TSyntax `ident) (color tag : TSyntax `nlexpr)
    (comparison : Option (_root_.Bool × TSyntax `nlexpr)) :
    CommandElabM EntryEffects := do
  let (readName, updated) ← freshReadName depth state destination
  let color ← checkedExpression updated.env color (.bytes 32)
  let tag ← checkedExpression updated.env tag .bool
  let (resultTy, query) ← match comparison with
    | none => pure (.uint balanceMaximum, ← `(Noctium.BalanceQuery.exact))
    | some (less, source) => do
      let limit ← checkedExpression updated.env source (.uint balanceMaximum)
      let direction ← if less then `(Bool.true) else `(Bool.false)
      pure (.bool, ← `(Noctium.BalanceQuery.compare $direction $limit))
  let term ← `(Noctium.Effect.readTokenBalance $(stringTerm readName) $color $tag $query)
  let updated := {updated with terms := updated.terms.push term}
  bindReadName updated destination.getId.toString readName resultTy
def elaborateBlockTimeRead (state : EntryEffects) (depth : Nat)
    (destination : TSyntax `ident) (before : _root_.Bool) (deadline : TSyntax `nlexpr)
    (complementGuard : Option (TSyntax `term) := none) :
    CommandElabM EntryEffects := do
  let value ← checkedExpression state.env deadline (.uint (2 ^ 64 - 1))
  let (name, updated) ← freshReadName depth state destination
  let direction ← if before then `(Bool.true) else `(Bool.false)
  let term ← `(Noctium.Effect.blockTimeCompare $(stringTerm name) $direction $value)
  let updated := {updated with terms := updated.terms.push term}
  let sourceName := destination.getId.toString
  let some guard := complementGuard | bindReadName updated sourceName name .bool
  let complemented ← `(Noctium.Expr.select (Noctium.Expr.ref $(stringTerm name))
    (Noctium.Expr.bool Bool.false) (Noctium.Expr.bool Bool.true))
  -- The inactive strict read produces false, so complement only an active observation.
  let result ← `(match ($guard : Option (Noctium.Expr Noctium.Ty.bool)) with
    | none => $complemented
    | some active => Noctium.Expr.select active $complemented (Noctium.Expr.bool Bool.false))
  pure {updated with env := (sourceName, .bool, result) :: updated.env}

def elaborateUnshieldedMintTo (state : EntryEffects)
    (domain amount isContract recipient : TSyntax `nlexpr) (destination : TSyntax `ident)
    (guard span : TSyntax `term) : CommandElabM EntryEffects := do
  ensureFresh state.env destination
  checkUnshieldedRecipientTag state isContract recipient
  let destinationName := destination.getId.toString
  let (selfName, nextLocal) := chooseBranchLocalName state.env
    (destinationName :: state.usedLocalNames) state.nextLocal "noctium_mint_self_"
  let selfIdent := mkIdent (Name.mkSimple selfName)
  let selfRef ← `(Noctium.Expr.ref (ty := Noctium.Ty.bytes 32) $(stringTerm selfName))
  let addressEnv := (selfName, Ty.bytes 32, selfRef) :: state.env
  let colorSource ← `(nlexpr| tokenType($domain, $selfIdent:ident))
  let selfSource ← `(nlexpr| $recipient == $selfIdent:ident)
  let color ← checkedExpression addressEnv colorSource (.bytes 32)
  let isSelf ← checkedExpression addressEnv selfSource .bool
  let domain ← checkedExpression state.env domain (.bytes 32)
  let mintAmount ← checkedExpression state.env amount (.uint (2 ^ 64 - 1))
  let wideAmount ← `(Noctium.Expr.cast (Noctium.Ty.uint $(natTerm balanceMaximum)) $mintAmount)
  let isContract ← checkedExpression state.env isContract .bool
  let recipient ← checkedExpression state.env recipient (.bytes 32)
  let mint ← `(Noctium.Effect.mintUnshielded $domain $mintAmount)
  let addressRead ← `(Noctium.Effect.readContractAddress $(stringTerm selfName))
  let claim ← `(Noctium.Effect.claimUnshieldedCoinSpend
    $color $wideAmount (Noctium.Expr.bool Bool.true) $isContract $recipient)
  let credit ← `(Noctium.Effect.incUnshieldedInputs $color $wideAmount (Noctium.Expr.bool Bool.true))
  let creditSelf ← `(Noctium.GuardedExpression.activityGuardWithin
    $isContract $isSelf)
  let (creditGuard, result) ← match guard with
    | `(term| none) => pure (← `(some $creditSelf), color)
    | `(term| some $active) => do
      let creditGuard ← `(some (Noctium.GuardedExpression.activityGuardWithin $active $creditSelf))
      let result ← `(Noctium.GuardedExpression.valueWithin $active $color)
      pure (creditGuard, result)
    | _ => throwError "invalid unshielded mint activity guard"
  pure {state with
    terms := state.terms.push mint |>.push addressRead |>.push claim |>.push credit
    spans := state.spans.push span |>.push span |>.push span
    guards := state.guards.push guard |>.push guard |>.push creditGuard
    env := (destinationName, .bytes 32, result) :: state.env
    nextLocal
    usedLocalNames := selfName :: state.usedLocalNames}

def elaborateCounterLessThan (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (threshold : TSyntax `nlexpr)
    (destination : TSyntax `ident) (depth : Nat) (state : EntryEffects) :
    CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  let treeSchema ← treeStateSchema schema storage
  let keys ← counterPathTerm state storage treeSchema sourceKeys
  let threshold ← checkedExpression state.env threshold (.uint (2 ^ 64 - 1))
  let (readName, updated) ← freshReadName depth state destination
  let term ← `(Noctium.Effect.counterLessThan
    $(stringTerm storage.getId.toString) $(stringTerm readName) $keys $threshold)
  bindReadName {updated with terms := updated.terms.push term}
    destination.getId.toString readName .bool

def bindMapRead (state : EntryEffects) (storage destination : TSyntax `ident)
    (readName : String) (valueTy : Ty) : CommandElabM EntryEffects := do
  let updated ← bindReadName state destination.getId.toString readName valueTy
  let metadata := state.collectionNominals storage
  let bindings := bindCircuitNominal updated.nominalUIntBindings destination.getId.toString
    metadata.scalarValue
  let fieldBindings := match metadata.scalarFieldValue with
    | none => updated.nominalFieldBindings
    | some field => (destination.getId.toString, some field) :: updated.nominalFieldBindings
  pure {updated with nominalUIntBindings := bindings, nominalFieldBindings := fieldBindings}

def elaborateTreeRead (storage destination : TSyntax `ident)
    (keys : List (TSyntax `nlexpr))
    (treeSchema : LedgerValueType) (depth : Nat) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (path, result) ← match treeSchema, keys with
    | .numberedSet _, [] => pure ([← numberedComponent 0], LedgerValueType.counter)
    | _, _ => lowerMapPath state storage treeSchema keys
  let keys ← pathKeysTerm path
  match result with
  | .scalar valueTy => do
    let (readName, updated) ← freshReadName depth state destination
    let term ← `(Noctium.Effect.readPath $(stringTerm storage.getId.toString)
      $(stringTerm readName) $keys $(← tyTerm valueTy))
    let updated := {updated with terms := updated.terms.push term}
    bindMapRead updated storage destination readName valueTy
  | .composite environment (.structure typeId) => do
    let fields ← if path.isEmpty then
      match LedgerValueType.cellRecordFields environment (.structure typeId) with
      | .ok fields => pure fields
      | .error message => throwErrorAt destination message
    else match LedgerValueType.mapRecordFields environment (.structure typeId) with
      | .ok fields => pure fields
      | .error message => throwErrorAt destination message
    let (readName, updated) ← freshReadName depth state destination
    let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
    let (updated, destinations) ← bindLedgerRecordFields updated destination depth fields fieldTypes
    let typeTerm ← `(Noctium.Types.CompositeType.structure $(stringTerm typeId))
    let term ← `(Noctium.Effect.readCompositePath
      $(stringTerm storage.getId.toString) $(stringTerm readName) $keys $typeTerm $destinations)
    pure {updated with terms := updated.terms.push term}
  | .composite .. => throwErrorAt destination "native composite ledger reads require a named structure"
  | .map .. => throwErrorAt destination "nested map read must select a scalar or composite value"
  | .numberedSet _ => throwErrorAt destination "expected a NumberedSet operation"
  | .set _ => throwErrorAt destination "Set members do not have readable values"
  | .recordSet .. => throwErrorAt destination "Set members do not have readable values"
  | .recordMapKey .. => throwErrorAt destination "record Map values require a typed record key read"
  | .recordMapComposite .. => throwErrorAt destination "record Map values require a typed record key read"
  | .«list» .. => throwErrorAt destination "List reads require head or length"
  | .merkleTree .. => throwErrorAt destination "MerkleTree values are read through their operations"
  | .counter => do
    let (readName, updated) ← freshReadName depth state destination
    let pathTerm ← pathKeysTerm path
    let ty := Ty.uint (2 ^ 64 - 1)
    let term ← `(Noctium.Effect.counterRead
      $(stringTerm storage.getId.toString) $(stringTerm readName) $pathTerm)
    let updated := {updated with terms := updated.terms.push term}
    bindReadName updated destination.getId.toString readName ty

def elaborateCounterBound (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (bound : TSyntax `term) (threshold : TSyntax `nlexpr)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  let treeSchema ← treeStateSchema schema storage
  let keys ← counterPathTerm state storage treeSchema sourceKeys
  let threshold ← checkedExpression state.env threshold (.uint (2 ^ 64 - 1))
  let term ← `(Noctium.Effect.counterBound
    $(stringTerm storage.getId.toString) $keys $bound $threshold)
  pure {state with terms := state.terms.push term}

def elaborateCounterAdjust (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (subtract : _root_.Bool)
    (amount : TSyntax `nlexpr) (state : EntryEffects) : CommandElabM EntryEffects := do
  let maximum := 2 ^ 32 - 1
  let value ← match (readTree amount).form with
    | .number (.literal n) => do
      unless n.getNat ≤ maximum do
        throwErrorAt amount "Counter adjustment exceeds the native u32 immediate"
      `(Noctium.Expr.uint $(natTerm maximum) $n)
    | _ => do
      let value ← checkedExpression state.env amount (.uint (2 ^ 16 - 1))
      `(Noctium.Expr.cast $(← tyTerm (.uint maximum)) $value)
  let (storage, keys) ← sourcePathParts path
  let treeSchema ← treeStateSchema schema storage
  let path ← counterPathTerm state storage treeSchema keys
  let direction ← if subtract then `(Bool.true) else `(Bool.false)
  let term ← `(Noctium.Effect.counterAdjust
    $(stringTerm storage.getId.toString) $path $direction $value)
  pure {state with terms := state.terms.push term}

def elaborateListLength (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (destinationId : TSyntax `ident)
    (depth : Nat) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, keys, _, _, _) ← lowerListPath schema state path
  let (readName, updated) ← freshReadName depth state destinationId
  let term ← `(Noctium.Effect.listLength
    $(stringTerm storage.getId.toString) $(stringTerm readName) $keys)
  let updated := {updated with terms := updated.terms.push term}
  bindReadName updated destinationId.getId.toString readName (.uint (2 ^ 64 - 1))

end Frontend.Core.Internal

private def listElementTypeTerm (source : Syntax) (type : Types.CompositeType) :
    CommandElabM (TSyntax `term) := do
  match type with
  | .scalar ty => `(Noctium.Types.CompositeType.scalar $(← tyTerm ty))
  | .structure id => `(Noctium.Types.CompositeType.structure $(stringTerm id))
  | _ => throwErrorAt source "List elements must be scalar values or named records"

namespace Frontend.Core.Internal

def elaborateListHead (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (destination : TSyntax `ident) (depth : Nat)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, keys, _, type, fields) ← lowerListPath schema state path
  let (readName, updated) ← freshReadName depth state destination
  let (updated, destinations) ← match type with
    | .scalar ty => do
      let updated ← bindReadName updated destination.getId.toString readName ty
      let nominalUInt := state.nominalUIntLists.lookup storage.getId.toString
      let nominalUIntBindings := bindCircuitNominal updated.nominalUIntBindings
        destination.getId.toString nominalUInt
      let interface := state.contractRefState.lookup storage.getId.toString
      let contractRefBindings := bindContractRef updated.contractRefBindings destination.getId.toString interface
      let updated := {updated with nominalUIntBindings, contractRefBindings}
      pure (updated, ← `([($(stringTerm readName), $(← tyTerm ty))]))
    | _ =>
      let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
      bindLedgerRecordFields updated destination depth fields fieldTypes
  let typeTerm ← listElementTypeTerm path type
  let term ← `(Noctium.Effect.listHead
    $(stringTerm storage.getId.toString) $(stringTerm readName) $keys $typeTerm $destinations)
  pure {updated with terms := updated.terms.push term}

def listLengthIsZero (storage : TSyntax `ident) (keys : TSyntax `term)
    (stem : String) (state : EntryEffects) :
    CommandElabM (EntryEffects × TSyntax `term) := do
  let (lengthName, nextLocal) := chooseBranchLocalName state.env
    state.usedLocalNames state.nextLocal stem
  let lengthEffect ← `(Noctium.Effect.listLength
    $(stringTerm storage.getId.toString) $(stringTerm lengthName) $keys)
  let maximum := 2 ^ 64 - 1
  let lengthType ← tyTerm (.uint maximum)
  let lengthRef ← `(@Noctium.Expr.ref $lengthType $(stringTerm lengthName))
  let zero ← `(Noctium.Expr.uint $(natTerm maximum) 0)
  let isZero ← `(Noctium.Expr.eq $lengthRef $zero)
  pure ({state with
    terms := state.terms.push lengthEffect
    nextLocal
    usedLocalNames := lengthName :: state.usedLocalNames}, isZero)

def elaborateListHeadOrDefault (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (present record : TSyntax `ident) (depth : Nat)
    (guard span : TSyntax `term) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, keys, environment, type, fields) ← lowerListPath schema state path
  ensureFresh state.env present
  let (state, isZero) ← listLengthIsZero storage keys "noctiumOptionalHeadLength" state
  let presentValue ← `(Noctium.Expr.eq $isZero (Noctium.Expr.bool Bool.false))
  let headGuard ← match guard with
    | `(term| none) => `(some $presentValue)
    | `(term| some $outer) =>
      `(some (Noctium.GuardedExpression.activityGuardWithin $outer $presentValue))
    | _ => throwError "invalid optional List head effect guard"
  let presentName := present.getId.toString
  let updated : EntryEffects := {
    state with
    env := (presentName, .bool, presentValue) :: state.env
    spans := state.spans.push span |>.push span
    guards := state.guards.push guard |>.push headGuard
  }
  let headed ← elaborateListHead schema path record depth updated
  match type with
  | .structure _ =>
    let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
    let nominalUIntFields := fieldTypes.filterMap fun (field, sourceType) =>
      sourceType.nominalUInt.map fun nominalUInt => (field, nominalUInt)
    pure {headed with optionalRecordHeads := {
      presentName
      recordName := record.getId.toString
      environment
      type
      fields
      fieldPaths := (LedgerValueType.listElementFieldPaths environment type).toOption.getD []
      nominalUIntFields
    } :: headed.optionalRecordHeads}
  | _ => pure headed

def elaborateListPushFront (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (payload : TSyntax `nlledgervalue)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, keys, _, type, fields) ← lowerListPath schema state path
  if state.constructing then
    let .scalar _ := type | throwErrorAt payload "unsupported constructor operation"
    unless (← sourcePathParts path).2.isEmpty do throwErrorAt path "unsupported constructor operation"
  let valuesTerm ← match payload with
    | `(nlledgervalue| $item:nlexpr) => do
      let .scalar ty := type
        | throwErrorAt payload "record List pushFront expects fields(...)"
      let contractRef := state.contractRefState.lookup storage.getId.toString
      let nominalUInt := state.nominalUIntLists.lookup storage.getId.toString
      let value ← checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings item
        {type := ty, nominalUInt, contractRef}
      `([Noctium.LedgerFieldExpr.mk $(← tyTerm ty) $value])
    | `(nlledgervalue| $items:nlleaves) => do
      if let .scalar _ := type then
        throwErrorAt payload "scalar List pushFront expects one value expression"
      let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
      elaborateLedgerFieldValues state items fields fieldTypes
    | _ => throwErrorAt payload "expected a List element"
  let typeTerm ← listElementTypeTerm path type
  let term ← `(Noctium.Effect.listPushFront
    $(stringTerm storage.getId.toString) $keys $typeTerm $valuesTerm)
  pure {state with terms := state.terms.push term}

def elaborateListPopFront (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, keys, _, _, _) ← lowerListPath schema state path
  let term ← `(Noctium.Effect.listPopFront $(stringTerm storage.getId.toString) $keys)
  pure {state with terms := state.terms.push term}

def collectionResetTerm (path : TSyntax `nlpath) (storage : TSyntax `ident)
    (keys : TSyntax `term) (keyCount : Nat) (value : LedgerValueType)
    (mapDefault : _root_.Bool := Bool.false) :
    CommandElabM (TSyntax `term) := do
  let name := stringTerm storage.getId.toString
  match value with
  | .counter => `(Noctium.Effect.counterReset $name $keys)
  | .«list» .. =>
    unless keyCount ≤ 13 do throwErrorAt path "List paths support at most 13 map keys in '{storage.getId}'"
    `(Noctium.Effect.listReset $name $keys)
  | .map .. | .set _ | .recordSet .. | .recordMapKey .. | .recordMapComposite .. =>
    `(Noctium.Effect.emptyMapPath $name $keys)
  | .merkleTree depth historic =>
    unless 1 ≤ keyCount && keyCount ≤ 12 do
      throwErrorAt path "nested MerkleTree paths require one to twelve map keys"
    unless 2 ≤ depth && depth ≤ 32 do
      throwErrorAt path "MerkleTree depth must be between 2 and 32"
    let historyTerm ← if historic then `(Bool.true) else `(Bool.false)
    let emptyHistory ← if historic && mapDefault then `(Bool.true) else `(Bool.false)
    `(Noctium.Effect.merkleTreeResetAt $name $keys $(natTerm depth) $historyTerm $emptyHistory)
  | _ => throwErrorAt path "reset requires a Counter, List, Map, Set or MerkleTree value"

def zeroLedgerFieldValues (fields : List (String × Ty)) :
    CommandElabM (Array (TSyntax `term)) := do
  fields.toArray.mapM fun (_, ty) => do
    let type ← tyTerm ty
    `(Noctium.LedgerFieldExpr.mk $type (Noctium.GuardedExpression.zeroValue $type))

def elaborateReset (schema : List (String × StateKind)) (path : TSyntax `nlpath)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  if let some (.tree (.numberedSet _)) := schema.lookup storage.getId.toString then
    unless sourceKeys.isEmpty do throwErrorAt path "NumberedSet reset requires a root path"
    let name := stringTerm storage.getId.toString
    let counterTerm ← `(Noctium.Effect.counterReset $name $(← pathKeysTerm [← numberedComponent 0]))
    let members ← `(Noctium.Effect.emptyMapPath $name $(← pathKeysTerm [← numberedComponent 1]))
    return {state with
      terms := (state.terms.push counterTerm).push members
      spans := state.spans.push state.spans.back!
      guards := state.guards.push state.guards.back!}
  if let some depth := (schema.lookup storage.getId.toString).bind StateKind.merkleTreeDepth? then
    unless sourceKeys.isEmpty do
      throwErrorAt path "root MerkleTree reset does not accept a key path"
    unless 2 ≤ depth && depth ≤ 32 do
      throwErrorAt path "MerkleTree depth must be between 2 and 32"
    let term ← `(Noctium.Effect.merkleTreeReset $(stringTerm storage.getId.toString))
    return {state with terms := state.terms.push term}
  if let some (.tree (.composite environment type)) := schema.lookup storage.getId.toString then
    unless sourceKeys.isEmpty do throwErrorAt path "cell reset does not accept a key path"
    let fields ← match LedgerValueType.cellRecordFields environment type with
      | .ok fields => pure fields
      | .error message => throwErrorAt path message
    let values ← zeroLedgerFieldValues fields
    let typeTerm ← match type with
      | .structure id => `(Noctium.Types.CompositeType.structure $(stringTerm id))
      | _ => throwErrorAt path "reset requires a named ledger record"
    let keys ← pathKeysTerm []
    let term ← `(Noctium.Effect.writeCompositePath
      $(stringTerm storage.getId.toString) $keys $typeTerm [$values,*])
    return {state with terms := state.terms.push term}
  if let some (.cell ty) := schema.lookup storage.getId.toString then
    unless sourceKeys.isEmpty do throwErrorAt path "cell reset does not accept a key path"
    let type ← tyTerm ty
    let value ← `(Noctium.GuardedExpression.zeroValue $type)
    let term ← `(Noctium.Effect.writeCell $(stringTerm storage.getId.toString) $type $value)
    return {state with terms := state.terms.push term}
  let treeSchema ← statePathSchema schema storage
  let (keys, value) ← lowerMapPath state storage treeSchema sourceKeys
  let keys ← pathKeysTerm keys
  let term ← collectionResetTerm path storage keys sourceKeys.length value
  pure {state with terms := state.terms.push term}

end Frontend.Core.Internal

end Noctium
