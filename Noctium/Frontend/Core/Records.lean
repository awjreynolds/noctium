import Noctium.Frontend.Core.Operations

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

namespace Frontend.Core.Internal

def elaborateMapDefault (schema : List (String × StateKind)) (path : TSyntax `nlpath)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  let name := stringTerm storage.getId.toString
  let term ← if let some (.map keyTy valueTy) := schema.lookup storage.getId.toString then do
    let [key] := sourceKeys | throwErrorAt path "insertDefault on a direct Map requires one key"
    let key ← checkedRootMapKey state storage key keyTy
    let type ← tyTerm valueTy
    `(Noctium.Effect.writeMap $name $(← tyTerm keyTy) $type $key
      (Noctium.GuardedExpression.zeroValue $type))
  else do
    let stateSchema ← statePathSchema schema storage
    let (keys, parent) ← lowerMapEntryPath state storage stateSchema sourceKeys
    let .map _ value := parent | throwErrorAt path "insertDefault requires a Map entry"
    match value with
    | .scalar ty => do
      let type ← tyTerm ty
      `(Noctium.Effect.writePath $name $keys $type (Noctium.GuardedExpression.zeroValue $type))
    | .composite environment (.structure id) => do
      let fields ← match LedgerValueType.mapRecordFields environment (.structure id) with
        | .ok fields => pure fields
        | .error message => throwErrorAt path message
      let values ← zeroLedgerFieldValues fields
      `(Noctium.Effect.writeCompositePath $name $keys
        (Noctium.Types.CompositeType.structure $(stringTerm id)) [$values,*])
    | .composite .. => throwErrorAt path "insertDefault requires a named ledger record"
    | value => collectionResetTerm path storage keys sourceKeys.length value Bool.true
  pure {state with terms := state.terms.push term}

def elaborateRecordMapDefault (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentPath : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (state : EntryEffects) :
    CommandElabM EntryEffects := do
  let name := stringTerm storage.getId.toString
  let treeSchema ← treeStateSchema schema storage
  let (parentKeys, valueSchema) ← lowerTreePath state.env treeSchema parentPath
  let parentKeys ← pathKeysTerm parentKeys
  let term ← match valueSchema with
    | .recordMapKey keyEnvironment keyType valueTy => do
      let keyFields ← match LedgerValueType.recordMapKeyFieldsAtDepth keyEnvironment keyType
          parentPath.length with
        | .ok fields => pure fields
        | .error message => throwErrorAt storage message
      let keyValues ← elaborateRecordMapKeyFields state storage payload keyFields
      let type ← tyTerm valueTy
      let value ← `(Noctium.GuardedExpression.zeroValue $type)
      `(Noctium.Effect.writeRecordMap $name $keyValues $type $value $parentKeys)
    | .recordMapComposite keyEnvironment keyType valueEnvironment valueType => do
      let keyFields ← match LedgerValueType.recordMapKeyFieldsAtDepth keyEnvironment keyType
          parentPath.length with
        | .ok fields => pure fields
        | .error message => throwErrorAt storage message
      let keyValues ← elaborateRecordMapKeyFields state storage payload keyFields
      let valueFields ← match LedgerValueType.mapRecordFields valueEnvironment valueType with
        | .ok fields => pure fields
        | .error message => throwErrorAt storage message
      let values ← zeroLedgerFieldValues valueFields
      let .structure valueTypeId := valueType
        | throwErrorAt storage "record Map values require a named structure"
      let type ← `(Noctium.Types.CompositeType.structure $(stringTerm valueTypeId))
      `(Noctium.Effect.writeRecordMapComposite $name $type $keyValues [$values,*]
        $parentKeys)
    | _ =>
      if parentPath.isEmpty then
        throwErrorAt storage "insertDefault with fields(...) requires a root record-key Map"
      else
        throwErrorAt storage
          "insertDefault with fields(...) requires a nested scalar- or record-valued record-key Map"
  pure {state with terms := state.terms.push term}

/-- Append a typed record write or reject a path outside a named record. -/
def elaborateCompositePathWrite (schema : List (String × StateKind))
    (storage : TSyntax `ident) (keys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (state : EntryEffects) : CommandElabM EntryEffects := do
  let treeSchema ← treeStateSchema schema storage
  let (path, result) ← lowerTreePath state.env treeSchema keys
  let (.composite environment type) := result
    | throwErrorAt payload "composite write must select a composite record"
  let fields ← match (if path.isEmpty then
      LedgerValueType.cellRecordFields environment type
    else LedgerValueType.mapRecordFields environment type) with
    | .ok fields => pure fields
    | .error message => throwErrorAt payload message
  let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
  let valueList ← elaborateLedgerFieldValues state payload fields fieldTypes
  let pathTerm ← pathKeysTerm path
  let typeTerm ← match type with
    | .structure id => `(Noctium.Types.CompositeType.structure $(stringTerm id))
    | _ => throwErrorAt payload "composite writes currently require a named structure"
  let term ← `(Noctium.Effect.writeCompositePath
    $(stringTerm storage.getId.toString) $pathTerm $typeTerm $valueList)
  pure {state with terms := state.terms.push term}

def elaborateMapRemove (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  let stateSchema ← statePathSchema schema storage
  let (keys, _) ← lowerMapEntryPath state storage stateSchema sourceKeys
  let term ← `(Noctium.Effect.removePath $(stringTerm storage.getId.toString) $keys)
  pure {state with terms := state.terms.push term}

def elaborateSetInsert (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (state : EntryEffects) (keeping := _root_.Bool.false) : CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  let stateSchema ← statePathSchema schema storage
  if let .numberedSet ty := stateSchema then
    let [key] := sourceKeys | throwErrorAt path "NumberedSet requires one key"
    let value ← checkedRootMapKey state storage key ty
    let advance ← if keeping then `(Bool.false) else `(Bool.true)
    let term ← `(Noctium.Effect.numberedInsert $(stringTerm storage.getId.toString)
      (Noctium.PathKey.mk $(← tyTerm ty) $value) $advance)
    return {state with terms := state.terms.push term}
  if keeping then
    throwErrorAt path "keepingNumber requires a NumberedSet"
  let (keys, parent) ← lowerMapEntryPath state storage stateSchema sourceKeys
  let .set _ := parent | throwErrorAt path "insert without a value requires a Set"
  let term ← `(Noctium.Effect.setInsert $(stringTerm storage.getId.toString) $keys)
  pure {state with terms := state.terms.push term}

def recordSetKeyValuesAt (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (state : EntryEffects) :
    CommandElabM (TSyntax `term × List (String × Ty) × TSyntax `term) := do
  let treeSchema ← treeStateSchema schema storage
  let (keys, valueSchema) ← lowerMapPath state storage treeSchema parentKeys
  let .recordSet environment type := valueSchema
    | throwErrorAt storage "typed record key operation requires a record Set"
  let fields ← match LedgerValueType.recordSetKeyFields environment type with
    | .ok fields => pure fields
    | .error message => throwErrorAt storage message
  let fieldTypes := (state.recordKeyFieldTypes.lookup storage.getId.toString).getD []
  let values ← elaborateLedgerFieldValues state payload fields fieldTypes
  pure (← pathKeysTerm keys, fields, values)

end Frontend.Core.Internal

private def recordSetKeyValues (schema : List (String × StateKind))
    (storage : TSyntax `ident) (payload : TSyntax `nlleaves) (state : EntryEffects) :
    CommandElabM (List (String × Ty) × TSyntax `term) := do
  let (_, fields, values) ← recordSetKeyValuesAt schema storage [] payload state
  pure (fields, values)

namespace Frontend.Core.Internal

def elaborateRecordSetMember (schema : List (String × StateKind))
    (storage : TSyntax `ident) (payload : TSyntax `nlleaves) (destination : TSyntax `ident)
    (depth : Nat) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (_, values) ← recordSetKeyValues schema storage payload state
  let (readName, updated) ← freshReadName depth state destination
  let term ← `(Noctium.Effect.memberRecordSet
    $(stringTerm storage.getId.toString) $(stringTerm readName) ([] : List Noctium.PathKey) $values)
  bindReadName {updated with terms := updated.terms.push term}
    destination.getId.toString readName .bool

def elaborateRecordSetMutation (schema : List (String × StateKind))
    (storage : TSyntax `ident) (payload : TSyntax `nlleaves) (inserting : _root_.Bool)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (_, values) ← recordSetKeyValues schema storage payload state
  let term ← if inserting then
    `(Noctium.Effect.setInsertRecord $(stringTerm storage.getId.toString) ([] : List Noctium.PathKey) $values)
  else
    `(Noctium.Effect.removeRecordSet $(stringTerm storage.getId.toString) ([] : List Noctium.PathKey) $values)
  pure {state with terms := state.terms.push term}

def elaborateNestedRecordSetMember (schema : List (String × StateKind))
    (storage : TSyntax `ident) (owner : TSyntax `nlexpr) (payload : TSyntax `nlleaves)
    (destination : TSyntax `ident) (depth : Nat) (state : EntryEffects) :
    CommandElabM EntryEffects := do
  let (keys, _, values) ← recordSetKeyValuesAt schema storage [owner] payload state
  let (readName, updated) ← freshReadName depth state destination
  let term ← `(Noctium.Effect.memberRecordSet
    $(stringTerm storage.getId.toString) $(stringTerm readName) $keys $values)
  bindReadName {updated with terms := updated.terms.push term}
    destination.getId.toString readName .bool

def elaborateNestedRecordSetMutation (schema : List (String × StateKind))
    (storage : TSyntax `ident) (owner : TSyntax `nlexpr) (payload : TSyntax `nlleaves)
    (inserting : _root_.Bool) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (keys, _, values) ← recordSetKeyValuesAt schema storage [owner] payload state
  let term ← if inserting then
    `(Noctium.Effect.setInsertRecord $(stringTerm storage.getId.toString) $keys $values)
  else
    `(Noctium.Effect.removeRecordSet $(stringTerm storage.getId.toString) $keys $values)
  pure {state with terms := state.terms.push term}

end Frontend.Core.Internal

private def recordMapFieldsAt (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (state : EntryEffects) :
    CommandElabM (TSyntax `term × LedgerValueType × List (String × Ty) × TSyntax `term) := do
  let treeSchema ← treeStateSchema schema storage
  let (keys, valueSchema) ← lowerTreePath state.env treeSchema parentKeys
  let (environment, type) ← match valueSchema with
    | .recordMapKey environment type _ | .recordMapComposite environment type _ _ =>
      pure (environment, type)
    | _ => throwErrorAt storage "typed record key operation requires a record-key Map"
  let fieldResult := match valueSchema with
    | .recordMapKey .. | .recordMapComposite .. =>
      LedgerValueType.recordMapKeyFieldsAtDepth environment type parentKeys.length
    | _ => LedgerValueType.ledgerRecordFields environment type
  let fields ← match fieldResult with
    | .ok fields => pure fields
    | .error message => throwErrorAt storage message
  let values ← elaborateRecordMapKeyFields state storage payload fields
  pure (← pathKeysTerm keys, valueSchema, fields, values)

private def recordMapKeyValuesAt (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (state : EntryEffects) :
    CommandElabM (TSyntax `term × List (String × Ty) × Ty × TSyntax `term) := do
  let (keys, valueSchema, fields, values) ← recordMapFieldsAt schema storage parentKeys payload state
  let .recordMapKey _ _ valueTy := valueSchema
    | throwErrorAt storage "typed record key operation requires a scalar-valued record-key Map"
  pure (keys, fields, valueTy, values)

namespace Frontend.Core.Internal

def nestedRecordMapAt (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (state : EntryEffects) : CommandElabM _root_.Bool := do
  let treeSchema ← treeStateSchema schema storage
  let (_, selected) ← lowerTreePath state.env treeSchema parentKeys
  pure (match selected with
    | .recordMapKey .. | .recordMapComposite .. => _root_.Bool.true
    | _ => _root_.Bool.false)

def nestedRecordMapCompositeAt (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (state : EntryEffects) : CommandElabM _root_.Bool := do
  let treeSchema ← treeStateSchema schema storage
  let (_, selected) ← lowerTreePath state.env treeSchema parentKeys
  pure (match selected with
    | .recordMapComposite .. => _root_.Bool.true
    | _ => _root_.Bool.false)

def elaborateRecordMapMember (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (destination : TSyntax `ident)
    (depth : Nat) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (keys, _, _, values) ← recordMapFieldsAt schema storage parentKeys payload state
  let (readName, updated) ← freshReadName depth state destination
  let term ← `(Noctium.Effect.memberRecordMap
    $(stringTerm storage.getId.toString) $(stringTerm readName) $values $keys)
  bindReadName {updated with terms := updated.terms.push term}
    destination.getId.toString readName .bool

def elaborateRecordMapRead (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (destination : TSyntax `ident)
    (depth : Nat) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (keys, _, valueTy, values) ← recordMapKeyValuesAt schema storage parentKeys payload state
  let (readName, updated) ← freshReadName depth state destination
  let term ← `(Noctium.Effect.readRecordMap
    $(stringTerm storage.getId.toString) $(stringTerm readName) $(← tyTerm valueTy) $values $keys)
  let destinationName := destination.getId.toString
  let updated ← bindReadName {updated with terms := updated.terms.push term}
    destinationName readName valueTy
  pure {updated with
    nominalUIntBindings := bindCircuitNominal updated.nominalUIntBindings destinationName
      (state.collectionNominals storage).scalarValue
    contractRefBindings := bindContractRef updated.contractRefBindings destinationName
      (state.contractRefState.lookup storage.getId.toString)}

end Frontend.Core.Internal

private def recordMapCompositeFieldsAt (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (state : EntryEffects) :
    CommandElabM (TSyntax `term × Types.CompositeType × List (String × Ty) ×
      Types.CompositeType × List (String × Ty)) := do
  let treeSchema ← treeStateSchema schema storage
  let (keys, selected) ← lowerTreePath state.env treeSchema parentKeys
  let .recordMapComposite keyEnvironment keyType valueEnvironment valueType := selected
    | throwErrorAt storage "typed record Map value operation requires a composite-valued record-key Map"
  let keyFieldResult := LedgerValueType.recordMapKeyFieldsAtDepth keyEnvironment keyType
    parentKeys.length
  let keyFields ← match keyFieldResult with
    | .ok fields => pure fields
    | .error message => throwErrorAt storage message
  let valueFields ← match LedgerValueType.mapRecordFields valueEnvironment valueType with
    | .ok fields => pure fields
    | .error message => throwErrorAt storage message
  pure (← pathKeysTerm keys, keyType, keyFields, valueType, valueFields)

namespace Frontend.Core.Internal

def elaborateRecordMapCompositeRead (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (destination : TSyntax `ident)
    (depth : Nat) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (parentPathTerm, _, keyFields, valueType, valueFields) ←
    recordMapCompositeFieldsAt schema storage parentKeys state
  let keyValues ← elaborateRecordMapKeyFields state storage payload keyFields
  let (readName, updated) ← freshReadName depth state destination
  let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
  let (updated, destinations) ← bindLedgerRecordFields updated destination depth valueFields fieldTypes
  let .structure valueTypeId := valueType
    | throwErrorAt storage "record Map values require a named structure"
  let typeTerm ← `(Noctium.Types.CompositeType.structure $(stringTerm valueTypeId))
  let term ← `(Noctium.Effect.readRecordMapComposite
    $(stringTerm storage.getId.toString) $(stringTerm readName) $typeTerm
    $keyValues $destinations $parentPathTerm)
  pure {updated with terms := updated.terms.push term}

def elaborateRecordMapCompositeWrite (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload valuePayload : TSyntax `nlleaves)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (parentPathTerm, _, keyFields, valueType, valueFields) ←
    recordMapCompositeFieldsAt schema storage parentKeys state
  let keyValues ← elaborateRecordMapKeyFields state storage payload keyFields
  let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
  let valueValues ← elaborateLedgerFieldValues state valuePayload valueFields fieldTypes
  let .structure valueTypeId := valueType
    | throwErrorAt storage "record Map values require a named structure"
  let typeTerm ← `(Noctium.Types.CompositeType.structure $(stringTerm valueTypeId))
  let term ← `(Noctium.Effect.writeRecordMapComposite
    $(stringTerm storage.getId.toString) $typeTerm $keyValues $valueValues $parentPathTerm)
  pure {state with terms := state.terms.push term}

def elaborateRecordMapWrite (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (value : TSyntax `nlexpr)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (keys, _, valueTy, values) ← recordMapKeyValuesAt schema storage parentKeys payload state
  let value ← checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings value
    {type := valueTy, nominalUInt := (state.collectionNominals storage).scalarValue,
      contractRef := state.contractRefState.lookup storage.getId.toString}
    state.nominalFieldBindings
  let term ← `(Noctium.Effect.writeRecordMap
    $(stringTerm storage.getId.toString) $values $(← tyTerm valueTy) $value $keys)
  pure {state with terms := state.terms.push term}

def elaborateRecordMapRemove (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (state : EntryEffects) :
    CommandElabM EntryEffects := do
  let (keys, _, _, values) ← recordMapFieldsAt schema storage parentKeys payload state
  let term ← `(Noctium.Effect.removeRecordMap $(stringTerm storage.getId.toString) $values $keys)
  pure {state with terms := state.terms.push term}

def mapError (schema : List (String × StateKind)) (storage : TSyntax `ident)
    (reason : String) : String :=
  let name := storage.getId.toString
  let maps := schema.filterMap fun
    | (key, .map ..) | (key, .tree _) => some key
    | _ => none
  if (schema.lookup name).isNone then
    s!"Unknown state map '{name}'.{spellingHint name maps}"
  else s!"{reason}, found '{name}'."

def sealedTextMessage (name : Name) : String :=
  s!"An entry cannot read or write sealed OpaqueString '{name}'.\nhelp: Use 'cell {name} : OpaqueString' for text an entry reads or writes."

def elaborateNamedPathRead (schema : List (String × StateKind))
    (operation : String) (path : TSyntax `nlpath) (destination : TSyntax `ident)
    (depth : Nat) (guard : TSyntax `term) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  let keyError := fun (keyTy : Ty) =>
    s!"Map '{storage.getId}' needs one key, found {sourceKeys.length}.\nhelp: Use '{operation} {storage.getId}[key] as {destination.getId}' with a {diagnosticType keyTy} key."
  match operation with
  | "length" => elaborateListLength schema path destination depth state
  | "isEmpty" => do
    unless sourceKeys.length < 16 do
      throwErrorAt path "map or set emptiness path exceeds the native index limit of 15 keys in '{storage.getId}'"
    let valueType ← statePathSchema schema storage
    let (keys, selected) ← lowerMapPath state storage valueType sourceKeys
    if let .«list» .. := selected then
      unless sourceKeys.length ≤ 13 do
        throwErrorAt path "List paths support at most 13 map keys in '{storage.getId}'"
      ensureFresh state.env destination
      let (updated, isZero) ← listLengthIsZero storage (← pathKeysTerm keys)
        "noctiumListEmptyLength" state
      let empty ← match guard with
        | `(term| none) => pure isZero
        | `(term| some $condition) =>
          `(Noctium.GuardedExpression.activityGuardWithin $condition $isZero)
        | _ => throwError "invalid List emptiness effect guard"
      return {updated with env := (destination.getId.toString, .bool, empty) :: updated.env}
    unless selected.isCollection do
      throwErrorAt path "isEmpty path must select a Map or Set"
    let (readName, updated) ← freshReadName depth state destination
    let pathTerm ← pathKeysTerm keys
    let term ← `(Noctium.Effect.mapIsEmpty
      $(stringTerm storage.getId.toString) $(stringTerm readName) $pathTerm)
    let updated := {updated with terms := updated.terms.push term}
    bindReadName updated destination.getId.toString readName .bool
  | "size" => do
    unless sourceKeys.length < 16 do
      throwErrorAt path "map or set size path exceeds the native index limit of 15 keys in '{storage.getId}'"
    let valueType ← statePathSchema schema storage
    let (keys, selected) ← lowerMapPath state storage valueType sourceKeys
    unless selected.isCollection do
      throwErrorAt path "size path must select a Map or Set"
    let (readName, updated) ← freshReadName depth state destination
    let pathTerm ← pathKeysTerm keys
    let term ← `(Noctium.Effect.mapSize
      $(stringTerm storage.getId.toString) $(stringTerm readName) $pathTerm)
    let updated := {updated with terms := updated.terms.push term}
    bindReadName updated destination.getId.toString readName (.uint (2 ^ 64 - 1))
  | "head" => elaborateListHead schema path destination depth state
  | "isFull" => do
    let (treeState, keys, _, _, nested) ← lowerMerkleTreePath schema state.env path
    let (readName, updated) ← freshReadName depth state destination
    let term ← if nested then
      `(Noctium.Effect.merkleTreeIsFullAt
        $(stringTerm treeState.getId.toString) $keys $(stringTerm readName))
    else
      `(Noctium.Effect.merkleTreeIsFull
        $(stringTerm treeState.getId.toString) $(stringTerm readName))
    bindReadName {updated with terms := updated.terms.push term}
      destination.getId.toString readName .bool
  | "read" =>
    match schema.lookup storage.getId.toString with
    | some (.cell ty) => do
      unless sourceKeys.isEmpty do
        throwErrorAt path s!"Cell '{storage.getId}' holds one value.\nhelp: Read the cell as 'read {storage.getId} as {destination.getId}'."
      let (readName, updated) ← freshReadName depth state destination
      let term ← `(Noctium.Effect.readCell
        $(stringTerm storage.getId.toString) $(stringTerm readName) $(← tyTerm ty))
      let updated := {updated with terms := updated.terms.push term}
      let updated ← bindReadName updated destination.getId.toString readName ty
      let nominalUInt := state.nominalUIntCells.lookup storage.getId.toString
      let nominalField := state.nominalFieldCells.lookup storage.getId.toString
      let contractRef := state.contractRefState.lookup storage.getId.toString
      pure {updated with
        nominalUIntBindings := bindCircuitNominal updated.nominalUIntBindings destination.getId.toString nominalUInt
        nominalFieldBindings := match nominalField with
        | none => updated.nominalFieldBindings
        | some field => (destination.getId.toString, some field) :: updated.nominalFieldBindings
        contractRefBindings := bindContractRef updated.contractRefBindings destination.getId.toString contractRef}
    | some (.map keyTy valueTy) => do
      let [key] := sourceKeys | throwErrorAt path (keyError keyTy)
      let (readName, updated) ← freshReadName depth state destination
      let loweredKey ← checkedRootMapKey state storage key keyTy
      let term ← `(Noctium.Effect.readMap
        $(stringTerm storage.getId.toString) $(stringTerm readName)
        $(← tyTerm keyTy) $(← tyTerm valueTy) $loweredKey)
      let updated := {updated with terms := updated.terms.push term}
      bindMapRead updated storage destination readName valueTy
    | some (.tree treeSchema) =>
      elaborateTreeRead storage destination sourceKeys treeSchema depth state
    | some .opaqueString =>
      throwErrorAt storage (sealedTextMessage storage.getId)
    | none =>
      let name := storage.getId.toString
      throwErrorAt storage s!"Unknown state '{name}'.{spellingHint name (schema.map Prod.fst)}"
    | _ => throwErrorAt storage "read requires a declared state cell or recursive tree"
  | "member" =>
    match schema.lookup storage.getId.toString with
    | some (.map keyTy valueTy) => do
      let [key] := sourceKeys | throwErrorAt path (keyError keyTy)
      let (readName, updated) ← freshReadName depth state destination
      let loweredKey ← checkedRootMapKey state storage key keyTy
      let term ← `(Noctium.Effect.readMember
        $(stringTerm storage.getId.toString) $(stringTerm readName)
        $(← tyTerm keyTy) $(← tyTerm valueTy) $loweredKey)
      let updated := {updated with terms := updated.terms.push term}
      bindReadName updated destination.getId.toString readName .bool
    | some (.tree treeSchema) => do
      unless sourceKeys.length > 0 do
        throwErrorAt path "tree membership requires at least one key"
      let (keys, _) ← lowerMapEntryPath state storage treeSchema sourceKeys
      let (readName, updated) ← freshReadName depth state destination
      let term ← `(Noctium.Effect.memberPath
        $(stringTerm storage.getId.toString) $(stringTerm readName) $keys)
      let updated := {updated with terms := updated.terms.push term}
      bindReadName updated destination.getId.toString readName .bool
    | _ => throwErrorAt storage (mapError schema storage "membership requires a declared state map")
  | _ => throwErrorAt path "unsupported Noctium state query"

end Frontend.Core.Internal

end Noctium
