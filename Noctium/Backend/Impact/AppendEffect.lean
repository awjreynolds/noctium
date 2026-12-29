import Noctium.Backend.Impact.StoredValues

namespace Noctium.Backend.Impact

private def contractCallerReads (start : Nat) : List Read :=
  -- The ledger also puts each Popeq result's value fields in the public input stream.
  (List.range 5).map fun field => {name := s!"_noctium_contract_caller_{start}_{field}", ty := .native}

private def splitPath (keys : List Aligned) : Except String (List Aligned × Aligned) := do
  if keys.isEmpty then throw "nested map path must contain at least one key"
  let some finalKey := keys.getLast? | throw "nested map path must contain at least one key"
  pure (keys.take (keys.length - 1), finalKey)

private def pathWriteOps (slot : Nat) (keys : List Aligned) (value : List Op)
    : Except String (List Op) := do
  let (parents, finalKey) ← splitPath keys
  let levels := keys.length + 1
  if levels >= 16 then throw "nested map insertion exceeds native Ins depth"
  pure ([.indexPath slot true parents, pushKey finalKey] ++ value ++ [.insert levels])

/-- Produce a keyed record insertion or reject an empty path or a depth above fifteen. -/
private def pathWriteCompositeOps (slot : Nat) (keys : List Aligned)
    (schema : Lean.Json) (values : List LedgerFieldExpr) : Except String (List Op) := do
  let (parents, finalKey) ← splitPath keys
  let levels := keys.length + 1
  if levels >= 16 then throw "nested map insertion exceeds native Ins depth"
  pure ([.indexPath slot true parents, pushKey finalKey,
    .pushFields schema values true, .insert levels])

private def stateSlot (state : List StateDecl) (name : String) : Except String Nat :=
  match state.findIdx? (·.name == name) with
  | some index => pure index
  | none => throw s!"unknown ledger state '{name}'"

/-- The first declaration selected by a source Cell effect has the requested type. -/
def CellDeclaration (state : List StateDecl) (name : String) (ty : Ty) : Prop :=
  ∃ declaration, state.find? (·.name == name) = some declaration ∧ declaration.kind = .cell ty

private def resolveTreeState (state : List StateDecl) (name : String)
    (keys : List PathKey) : Except String LedgerValueType := do
  let some declaration := state.find? (·.name == name) | throw s!"unknown tree state '{name}'"
  let .tree schema := declaration.kind | throw s!"state '{name}' is not a recursive tree"
  schema.resolvePath keys

private def recordSetKeySchema (state : List StateDecl) (name : String)
    (keys : List PathKey) (values : List LedgerFieldExpr) :
    Except String (Nat × Lean.Json) := do
  let slot ← stateSlot state name
  let .recordSet environment type ← resolveTreeState state name keys
    | throw s!"path does not select a record Set in '{name}'"
  let fields ← LedgerValueType.recordSetKeyFields environment type
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "record Set key field type mismatch"
  let schema ← recordSchemaForFields environment type fields
  pure (slot, schema)

private def recordSetInsertOps (slot : Nat) (keys : List Aligned)
    (schema : Lean.Json) (values : List LedgerFieldExpr) : Except String (List Op) := do
  let levels := keys.length + 2
  if levels >= 16 then throw "nested record Set insertion exceeds native Ins depth"
  pure [.indexPath slot true keys, .pushFields schema values false,
    .push (.field (.native 1)), .newMap, .insert levels]

private def recordMapKeySchema (state : List StateDecl) (name : String)
    (values : List LedgerFieldExpr) (parentKeys : List PathKey) :
    Except String (Nat × Lean.Json × Ty) := do
  let slot ← stateSlot state name
  let .recordMapKey environment type valueTy ← resolveTreeState state name parentKeys
    | throw s!"path does not select a scalar-valued record-key Map in '{name}'"
  let fields ← LedgerValueType.recordMapKeyFieldsAtDepth environment type parentKeys.length
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "record Map key field type mismatch"
  let schema ← recordSchemaForFields environment type fields
  pure (slot, schema, valueTy)

private def anyRecordMapKeySchema (state : List StateDecl) (name : String)
    (values : List LedgerFieldExpr) (parentKeys : List PathKey) :
    Except String (Nat × Lean.Json) := do
  let slot ← stateSlot state name
  let selected ← resolveTreeState state name parentKeys
  let (environment, type) ← match selected with
    | .recordMapKey environment type _ => pure (environment, type)
    | .recordMapComposite environment type _ _ => pure (environment, type)
    | _ => throw s!"state '{name}' is not a record-key Map"
  let fields ← match selected with
    | .recordMapKey .. | .recordMapComposite .. =>
      LedgerValueType.recordMapKeyFieldsAtDepth environment type parentKeys.length
    | _ => LedgerValueType.ledgerRecordFields environment type
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "record Map key field type mismatch"
  let schema ← recordSchemaForFields environment type fields
  pure (slot, schema)

private def recordMapCompositeSchemas (state : List StateDecl) (name : String)
    (parentKeys : List PathKey) (keyValues valueValues : List LedgerFieldExpr) : Except String
      (Nat × Lean.Json × Lean.Json × Types.CompositeType) := do
  let slot ← stateSlot state name
  if parentKeys.length > 13 then
    throw "record Map parent path exceeds the native insertion depth"
  let selected ← if parentKeys.isEmpty then do
    let some declaration := state[slot]?
      | throw s!"unknown composite-valued record-key Map '{name}'"
    let .tree schema := declaration.kind
      | throw s!"state '{name}' is not a composite-valued record-key Map"
    pure schema
  else resolveTreeState state name parentKeys
  let .recordMapComposite keyEnvironment keyType valueEnvironment valueType := selected
    | if parentKeys.isEmpty then
        throw s!"state '{name}' is not a composite-valued record-key Map"
      else throw s!"path does not select a composite-valued record-key Map in '{name}'"
  let keyFields ← LedgerValueType.recordMapKeyFieldsAtDepth keyEnvironment keyType
    parentKeys.length
  unless keyFields.map Prod.snd == keyValues.map LedgerFieldExpr.ty do
    throw "record Map key field type mismatch"
  let valueFields ← LedgerValueType.mapRecordFields valueEnvironment valueType
  unless valueFields.map Prod.snd == valueValues.map LedgerFieldExpr.ty do
    throw "record Map value field type mismatch"
  let keySchema ← recordSchemaForFields keyEnvironment keyType keyFields
  let valueSchema ← cellRecordSchema valueEnvironment valueType
  pure (slot, keySchema, valueSchema, valueType)

/-- Return record write operations or reject a mismatched record type or field type sequence. -/
private def compositeWritePathOps (state : List StateDecl) (name : String)
    (keys : List PathKey) (type : Types.CompositeType) (values : List LedgerFieldExpr) :
    Except String (List Op) := do
  let slot ← stateSlot state name
  let (environment, fields) ← if keys.isEmpty then do
    let some declaration := state.find? (·.name == name)
      | throw s!"unknown root composite Cell '{name}'"
    let .tree (.composite environment foundType) := declaration.kind
      | throw "root composite write must target a checked record Cell"
    unless foundType == type do throw "nested composite write type mismatch"
    pure (environment, ← LedgerValueType.cellRecordFields environment type)
  else do
    let .composite environment foundType ← resolveTreeState state name keys
      | throw "nested composite write must select a composite value"
    unless foundType == type do throw "nested composite write type mismatch"
    pure (environment, ← LedgerValueType.mapRecordFields environment type)
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "nested composite write field type mismatch"
  let alignedKeys ← nativePathKeys keys
  let schema ← if keys.isEmpty then cellRecordSchema environment type
    else recordSchemaForFields environment type fields
  if keys.isEmpty then
    pure [.push (slotKey slot), .pushFields schema values true, .insert 1]
  else pathWriteCompositeOps slot alignedKeys schema values

private def resolveCounterState (state : List StateDecl) (name : String)
    (keys : List PathKey) : Except String Unit := do
  let some declaration := state.find? (·.name == name) | throw s!"unknown Counter state '{name}'"
  let .tree schema := declaration.kind | throw s!"state '{name}' is not a recursive tree"
  schema.counterPath keys

private def resolveListState (state : List StateDecl) (name : String)
    (keys : List PathKey) :
    Except String (Types.CompositeEnv × Types.CompositeType × List (String × Ty)) := do
  let some declaration := state.find? (·.name == name) | throw s!"unknown List state '{name}'"
  let .tree schema := declaration.kind | throw s!"state '{name}' is not a recursive tree"
  schema.listPath keys

private def mapSizeOp (state : List StateDecl) (name destination : String)
    (keys : List PathKey) : Except String Op := do
  let slot ← stateSlot state name
  let some declaration := state[slot]? | throw s!"unknown map state '{name}'"
  declaration.kind.validateCollectionPath keys
  pure (.mapSize slot (← nativePathKeys keys) (.ref destination))

private def mapIsEmptyOp (state : List StateDecl) (name destination : String)
    (keys : List PathKey) : Except String Op := do
  let slot ← stateSlot state name
  let some declaration := state[slot]? | throw s!"unknown map state '{name}'"
  declaration.kind.validateCollectionPath keys
  pure (.mapIsEmpty slot (← nativePathKeys keys) destination)

private def counterLessThanOp (state : List StateDecl) (name destination : String)
    (keys : List PathKey) (threshold : Expr (.uint (2 ^ 64 - 1))) : Except String Op := do
  let slot ← stateSlot state name
  resolveCounterState state name keys
  pure (.counterLessThan slot (← nativePathKeys keys) threshold destination)

private def setInsertOps (state : List StateDecl) (name : String)
    (keys : List PathKey) : Except String (List Op) := do
  let slot ← stateSlot state name
  let some {kind := .tree schema, ..} := state[slot]?
    | throw s!"unknown set state '{name}'"
  let .set _ ← schema.entryParent keys
    | throw "set insertion path must select a Set"
  pathWriteOps slot (← nativePathKeys keys) [.push (.field (.native 1)), .newMap]

private def emptyMapOps (state : List StateDecl) (name : String)
    (keys : List PathKey) : Except String (List Op) := do
  let slot ← stateSlot state name
  let some declaration := state[slot]? | throw s!"unknown map state '{name}'"
  declaration.kind.validateCollectionPath keys
  if keys.isEmpty then
    pure ([.push (slotKey slot), .push (.field (.native 2)), .newMap, .insert 1])
  else
    pathWriteOps slot (← nativePathKeys keys) [.push (.field (.native 2)), .newMap]

private def merkleTreeSlotAndDepth (state : List StateDecl) (name : String) :
    Except String (Nat × Nat × Bool) := do
  let slot ← stateSlot state name
  let some declaration := state[slot]? | throw s!"unknown MerkleTree state '{name}'"
  let some depth := declaration.kind.merkleTreeDepth?
    | throw s!"unknown MerkleTree state '{name}'"
  unless 2 ≤ depth && depth ≤ 32 do
    throw "MerkleTree depth must be between 2 and 32"
  pure (slot, depth, declaration.kind.isHistoricMerkleTree)

private def merkleTreeIsFullOp (state : List StateDecl) (name destination : String) :
    Except String Op := do
  let (slot, depth, _) ← merkleTreeSlotAndDepth state name
  pure (.merkleTreeIsFull slot depth destination)

private def merkleTreeCheckRootOp (state : List StateDecl) (name : String)
    (expected : Expr .native) (destination : String) : Except String Op := do
  let (slot, depth, historic) ← merkleTreeSlotAndDepth state name
  pure (if historic then .historicMerkleTreeCheckRoot slot depth expected destination
    else .merkleTreeCheckRoot slot depth expected destination)

private def merkleTreeInsertHashOp (state : List StateDecl) (name : String)
    (hash : Expr (.bytes 32)) : Except String Op := do
  let (slot, depth, historic) ← merkleTreeSlotAndDepth state name
  pure (if historic then .historicMerkleTreeInsertHash slot depth hash
    else .merkleTreeInsertHash slot depth hash)

private def merkleTreeInsertHashIndexOp (state : List StateDecl) (name : String)
    (hash : Expr (.bytes 32)) (index : Expr (.uint (2 ^ 64 - 1))) : Except String Op := do
  let (slot, depth, historic) ← merkleTreeSlotAndDepth state name
  pure (if historic then .historicMerkleTreeInsertHashIndex slot depth hash index
    else .merkleTreeInsertHashIndex slot depth hash index)

private def merkleTreeResetOp (state : List StateDecl) (name : String) :
    Except String Op := do
  let (slot, depth, historic) ← merkleTreeSlotAndDepth state name
  pure (if historic then .historicMerkleTreeReset slot depth else .merkleTreeReset slot depth)

private def merkleTreeResetHistoryOp (state : List StateDecl) (name : String) :
    Except String Op := do
  let (slot, depth, historic) ← merkleTreeSlotAndDepth state name
  unless historic do throw "resetHistory requires a HistoricMerkleTree"
  pure (.merkleTreeResetHistory slot depth)

private def merkleTreePathOpConfig (state : List StateDecl) (name : String)
    (keys : List PathKey) : Except String (Nat × Nat × Bool × List Aligned) := do
  let slot ← stateSlot state name
  let some declaration := state[slot]?
    | throw s!"unknown MerkleTree state '{name}'"
  let .tree schema := declaration.kind
    | throw s!"state '{name}' is not a recursive tree"
  let (depth, historic) ← schema.merkleTreePathConfig keys
  pure (slot, depth, historic, ← nativePathKeys keys)

private def merkleTreeIsFullAtOp (state : List StateDecl) (name destination : String)
    (keys : List PathKey) : Except String Op := do
  let (slot, depth, _, keys) ← merkleTreePathOpConfig state name keys
  pure (.merkleTreeIsFullAt slot depth keys destination)

private def merkleTreeCheckRootAtOp (state : List StateDecl) (name : String)
    (keys : List PathKey) (expected : Expr .native) (destination : String) :
    Except String Op := do
  let (slot, depth, historic, keys) ← merkleTreePathOpConfig state name keys
  pure (.merkleTreeCheckRootAt slot depth historic keys expected destination)

private def merkleTreeInsertHashAtOp (state : List StateDecl) (name : String)
    (keys : List PathKey) (hash : Expr (.bytes 32)) : Except String Op := do
  let (slot, depth, historic, keys) ← merkleTreePathOpConfig state name keys
  pure (.merkleTreeInsertHashAt slot depth historic keys hash)

private def merkleTreeInsertHashIndexAtOp (state : List StateDecl) (name : String)
    (keys : List PathKey) (hash : Expr (.bytes 32))
    (index : Expr (.uint (2 ^ 64 - 1))) : Except String Op := do
  let (slot, depth, historic, keys) ← merkleTreePathOpConfig state name keys
  pure (.merkleTreeInsertHashIndexAt slot depth historic keys hash index)

private def merkleTreeResetAtOp (state : List StateDecl) (name : String)
    (keys : List PathKey) (depth : Nat) (historic emptyHistory : Bool) : Except String Op := do
  if emptyHistory && keys.isEmpty then
    throw "empty-history reset requires a nested HistoricMerkleTree"
  let (slot, foundDepth, foundHistoric, keys) ← merkleTreePathOpConfig state name keys
  unless depth == foundDepth && historic == foundHistoric do
    throw "nested MerkleTree reset schema mismatch"
  if emptyHistory && !historic then
    throw "empty-history reset requires a HistoricMerkleTree"
  pure (.merkleTreeResetAt slot depth historic keys emptyHistory)

private def merkleTreeResetHistoryAtOp (state : List StateDecl) (name : String)
    (keys : List PathKey) : Except String Op := do
  let (slot, depth, historic, keys) ← merkleTreePathOpConfig state name keys
  unless historic do throw "resetHistory requires a HistoricMerkleTree"
  pure (.merkleTreeResetHistoryAt slot depth keys)

/-- Extend the plan for one effect or return a lowering error. -/
def appendEffect (state : List StateDecl) (effect : Effect)
    (plan : Plan) : Except String Plan := do
  match effect with
  | .readCell name destination ty =>
    let slot ← stateSlot state name
    let value ← storageReadValue ty destination
    pure { plan with
      operations := plan.operations ++ [.dup, .index slot, value]
      reads := plan.reads ++ [{name := destination, ty}] }
  | .merkleTreeIsFull name destination => do
    let operation ← merkleTreeIsFullOp state name destination
    pure {plan with
      operations := plan.operations ++ [operation]
      reads := plan.reads ++ [{name := destination, ty := .bool}]}
  | .merkleTreeCheckRoot name expected destination => do
    let operation ← merkleTreeCheckRootOp state name expected destination
    pure {plan with
      operations := plan.operations ++ [operation]
      reads := plan.reads ++ [{name := destination, ty := .bool}]}
  | .merkleTreeInsertHash name hash => do
    let operation ← merkleTreeInsertHashOp state name hash
    pure {plan with operations := plan.operations ++ [operation]}
  | .merkleTreeInsertHashIndex name hash index => do
    let operation ← merkleTreeInsertHashIndexOp state name hash index
    pure {plan with operations := plan.operations ++ [operation]}
  | .merkleTreeReset name => do
    let operation ← merkleTreeResetOp state name
    pure {plan with operations := plan.operations ++ [operation]}
  | .merkleTreeResetHistory name => do
    let operation ← merkleTreeResetHistoryOp state name
    pure {plan with operations := plan.operations ++ [operation]}
  | .merkleTreeIsFullAt name keys destination =>
    pure {plan with
      operations := plan.operations ++ [← merkleTreeIsFullAtOp state name destination keys]
      reads := plan.reads ++ [{name := destination, ty := .bool}]}
  | .merkleTreeCheckRootAt name keys expected destination =>
    pure {plan with
      operations := plan.operations ++ [← merkleTreeCheckRootAtOp state name keys expected destination]
      reads := plan.reads ++ [{name := destination, ty := .bool}]}
  | .merkleTreeInsertHashAt name keys hash =>
    pure {plan with operations := plan.operations ++ [← merkleTreeInsertHashAtOp state name keys hash]}
  | .merkleTreeInsertHashIndexAt name keys hash index =>
    pure {plan with operations := plan.operations ++ [
      ← merkleTreeInsertHashIndexAtOp state name keys hash index]}
  | .merkleTreeResetAt name keys depth historic emptyHistory =>
    pure {plan with operations := plan.operations ++ [
      ← merkleTreeResetAtOp state name keys depth historic emptyHistory]}
  | .merkleTreeResetHistoryAt name keys =>
    pure {plan with operations := plan.operations ++ [
      ← merkleTreeResetHistoryAtOp state name keys]}
  | .require condition =>
    pure {plan with guards := plan.guards ++ [condition]}
  | .claimContractCall address entryPointHash commitment =>
    pure {plan with operations := plan.operations ++ [
      .claimContractCall address entryPointHash commitment]}
  | .claimShielded kind digest =>
    pure {plan with operations := plan.operations ++ [.claimShielded kind digest]}
  | .shielded action nonce color amount address =>
    pure {plan with operations := plan.operations ++ [.shielded action nonce color amount address]}
  | .checkpoint => pure {plan with operations := plan.operations ++ [.checkpoint]}
  | .mintShielded domain amount =>
    pure {plan with operations := plan.operations ++ [.mintShielded domain amount]}
  | .mintUnshielded domain amount =>
    pure {plan with operations := plan.operations ++ [.mintUnshielded domain amount]}
  | .incUnshieldedInputs color amount isUnshielded =>
    pure {plan with operations := plan.operations ++ [
      .incUnshieldedInputs color amount isUnshielded]}
  | .incUnshieldedOutputs color amount isUnshielded =>
    pure {plan with operations := plan.operations ++ [
      .incUnshieldedOutputs color amount isUnshielded]}
  | .claimUnshieldedCoinSpend color amount isUnshielded isContract recipient =>
    pure {plan with operations := plan.operations ++ [
      .claimUnshieldedCoinSpend color amount isUnshielded isContract recipient]}
  | .emitEvent kind payload =>
    pure {plan with operations := plan.operations ++ [.emitEvent kind payload]}
  | .requireContractCaller address =>
    pure {plan with
      operations := plan.operations ++ [.requireContractCaller address]
      reads := plan.reads ++ contractCallerReads plan.reads.length}
  | .readCaller destinations =>
    pure {plan with
      operations := plan.operations ++ [.readCaller destinations]
      reads := plan.reads ++ destinations.types.map (fun (name, ty) => {name, ty})}
  | .readContractAddress destination =>
    pure {plan with
      operations := plan.operations ++ [.readContractAddress destination]
      reads := plan.reads ++ [{name := destination, ty := .bytes 32}]}
  | .readTokenBalance destination color isUnshielded query =>
    pure {plan with
      operations := plan.operations ++ [.readTokenBalance destination color isUnshielded query]
      reads := plan.reads ++ [{name := destination, ty := query.resultType}]}
  | .blockTimeCompare destination before deadline =>
    pure {plan with
      operations := plan.operations ++ [.blockTimeCompare destination before deadline]
      reads := plan.reads ++ [{name := destination, ty := .bool}]}
  | .requireAbsent name _ key =>
    let slot ← stateSlot state name
    let key ← nativeAligned _ key
    let readName := s!"_noctium_absence_{plan.reads.length}"
    pure { plan with
      operations := plan.operations ++ [
        .dup, .index slot, pushKey key, .member, .popeq (.bit false)]
      reads := plan.reads ++ [{name := readName, ty := .bool}]
      guards := plan.guards ++ [.eq (.ref readName : Expr .bool) (.bool false)] }
  | .writeCell name ty value =>
    let slot ← stateSlot state name
    let value ← storageWriteValue ty value
    pure {plan with operations := plan.operations ++ [
      .push (slotKey slot), value, .insert 1]}
  | .writeMap name _ ty key value =>
    let slot ← stateSlot state name
    let key ← nativeAligned _ key
    let value ← storageWriteValue ty value
    pure {plan with operations := plan.operations ++ [
      .index slot true, pushKey key,
      value, .insert 2]}
  | .writeRecordMap name values ty value parentKeys => do
    let (slot, schema, foundTy) ← recordMapKeySchema state name values parentKeys
    unless foundTy == ty do throw "record Map value type mismatch"
    let keys ← nativePathKeys parentKeys
    let value ← storageWriteValue ty value
    let levels := keys.length + 2
    if levels >= 16 then throw "nested record Map insertion exceeds native Ins depth"
    pure {plan with operations := plan.operations ++ [
      .indexPath slot true keys, .pushFields schema values false, value, .insert levels]}
  | .writeRecordMapComposite name valueType keyValues valueValues parentKeys => do
    let (slot, keySchema, valueSchema, foundType) ←
      recordMapCompositeSchemas state name parentKeys keyValues valueValues
    unless foundType == valueType do throw "record Map value type mismatch"
    let keys ← nativePathKeys parentKeys
    let levels := keys.length + 2
    if levels >= 16 then throw "nested record Map insertion exceeds native Ins depth"
    pure {plan with operations := plan.operations ++ [
      .indexPath slot true keys, .pushFields keySchema keyValues false,
      .pushFields valueSchema valueValues true, .insert levels]}
  | .removeRecordMap name values parentKeys => do
    let (slot, schema) ← anyRecordMapKeySchema state name values parentKeys
    pure {plan with operations := plan.operations ++ [
      .mapRemoveRecord slot schema (← nativePathKeys parentKeys) values]}
  | .readMap name destination _ ty key => do
    let slot ← stateSlot state name
    let key ← nativeAligned _ key
    let value ← storageReadValue ty destination
    pure { plan with
      operations := plan.operations ++ [
        .dup, .mapIndex slot key,
        value]
      reads := plan.reads ++ [{name := destination, ty}] }
  | .readRecordMap name destination ty values parentKeys => do
    let (slot, schema, foundTy) ← recordMapKeySchema state name values parentKeys
    unless foundTy == ty do throw "record Map value type mismatch"
    let value ← storageReadValue ty destination
    pure {plan with
      operations := plan.operations ++ [
        .dup, .indexRecordPath slot schema values (← nativePathKeys parentKeys), value]
      reads := plan.reads ++ [{name := destination, ty}]}
  | .readRecordMapComposite name destination valueType values destinations parentKeys => do
    let fields := destinations.map fun (fieldName, ty) => .mk ty (.ref fieldName)
    let (slot, keySchema, valueSchema, foundType) ←
      recordMapCompositeSchemas state name parentKeys values fields
    unless foundType == valueType do throw "record Map value type mismatch"
    let read : Read := {name := destination, ty := .native, components := destinations, schema := some valueSchema}
    pure {plan with
      operations := plan.operations ++ [
        .dup, .indexRecordPath slot keySchema values (← nativePathKeys parentKeys),
        .popeqFields valueSchema fields],
      reads := plan.reads ++ [read]}
  | .readMember name destination _ _ key => do
    let slot ← stateSlot state name
    let key ← nativeAligned _ key
    pure { plan with
      operations := plan.operations ++ [
        .dup, .index slot, pushKey key, .member,
        .popeq (.bitExpr (.ref destination))]
      reads := plan.reads ++ [{name := destination, ty := .bool}] }
  | .readPath name destination keys ty => do
    let slot ← stateSlot state name
    let keys ← nativePathKeys keys
    let value ← storageReadValue ty destination
    pure {plan with
      operations := plan.operations ++ [.dup, .indexPath slot false keys, value]
      reads := plan.reads ++ [{name := destination, ty}]}
  | .counterRead name destination keys => do
    let slot ← stateSlot state name
    resolveCounterState state name keys
    let keys ← nativePathKeys keys
    let value : Expr (.uint (2 ^ 64 - 1)) := .ref destination
    pure {plan with
      operations := plan.operations ++ [.dup, .indexPath slot false keys, .popeq (.counter value)]
      reads := plan.reads ++ [{name := destination, ty := .uint (2 ^ 64 - 1)}]}
  | .counterLessThan name destination keys threshold => do
    pure {plan with
      operations := plan.operations ++ [← counterLessThanOp state name destination keys threshold]
      reads := plan.reads ++ [{name := destination, ty := .bool}]}
  | .listLength name destination keys => do
    let slot ← stateSlot state name
    discard (resolveListState state name keys)
    let alignedKeys ← nativePathKeys keys
    let value : Expr (.uint (2 ^ 64 - 1)) := .ref destination
    pure {plan with
      operations := plan.operations ++ [.listLength slot alignedKeys value]
      reads := plan.reads ++ [{name := destination, ty := .uint (2 ^ 64 - 1)}]}
  | .mapIsEmpty name destination keys => do
    pure {plan with
      operations := plan.operations ++ [← mapIsEmptyOp state name destination keys]
      reads := plan.reads ++ [{name := destination, ty := .bool}]}
  | .mapSize name destination keys => do
    pure {plan with
      operations := plan.operations ++ [← mapSizeOp state name destination keys]
      reads := plan.reads ++ [{name := destination, ty := .uint (2 ^ 64 - 1)}]}
  | .listHead name destination keys type destinations => do
    let slot ← stateSlot state name
    let (environment, foundType, fields) ← resolveListState state name keys
    unless foundType == type do throw "List head record type mismatch"
    let alignedKeys ← nativePathKeys keys
    let (schema, values, read) ← listHeadParts environment type destination fields destinations
    pure {plan with
      operations := plan.operations ++ [.listHead slot alignedKeys schema values]
      reads := plan.reads ++ [read]}
  | .listPushFront name keys type values => do
    let slot ← stateSlot state name
    let (environment, foundType, fields) ← resolveListState state name keys
    unless foundType == type do throw "List push record type mismatch"
    unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
      throw "List push record field type mismatch"
    let alignedKeys ← nativePathKeys keys
    let schema ← listElementOperationSchema environment type
    pure {plan with operations := plan.operations ++ [
      .listPushFront slot alignedKeys schema values]}
  | .listPopFront name keys => do
    let slot ← stateSlot state name
    discard (resolveListState state name keys)
    let alignedKeys ← nativePathKeys keys
    pure {plan with operations := plan.operations ++ [.listPopFront slot alignedKeys]}
  | .listReset name keys => do
    let slot ← stateSlot state name
    discard (resolveListState state name keys)
    let alignedKeys ← nativePathKeys keys
    pure {plan with operations := plan.operations ++ [.listReset slot alignedKeys]}
  | .removePath name keys => do
    let slot ← stateSlot state name
    let some declaration := state.find? (·.name == name)
      | throw s!"unknown map or set state '{name}'"
    let some schema := declaration.kind.pathSchema
      | throw s!"state '{name}' is not a map or set"
    schema.removalPath keys
    let alignedKeys ← nativePathKeys keys
    pure {plan with operations := plan.operations ++ [.mapRemove slot alignedKeys]}
  | .readCompositePath name destination keys type destinations => do
    let slot ← stateSlot state name
    let .composite environment foundType ← resolveTreeState state name keys
      | throw "nested composite read must select a composite value"
    unless foundType == type do throw "nested composite read type mismatch"
    let fields ← if keys.isEmpty then LedgerValueType.cellRecordFields environment type
      else LedgerValueType.mapRecordFields environment type
    unless fields.map Prod.snd == destinations.map Prod.snd do
      throw "nested composite read destination type mismatch"
    let alignedKeys ← nativePathKeys keys
    let schema ← if keys.isEmpty then cellRecordSchema environment type
      else recordSchemaForFields environment type fields
    let values := destinations.map fun (name, ty) => refLedgerFieldExpr name ty
    let components := destinations
    pure {plan with
      operations := plan.operations ++ [
        .dup, .indexPath slot false alignedKeys, .popeqFields schema values]
      reads := plan.reads ++ [{name := destination, ty := .native, components := components, schema := some schema}]}
  | .memberPath name destination keys => do
    let slot ← stateSlot state name
    let keys ← nativePathKeys keys
    let (parents, finalKey) ← splitPath keys
    pure {plan with
      operations := plan.operations ++ [
        .dup, .indexPath slot false parents, pushKey finalKey, .member,
        .popeq (.bitExpr (.ref destination))]
      reads := plan.reads ++ [{name := destination, ty := .bool}]}
  | .memberRecordSet name destination keys values => do
    let (slot, schema) ← recordSetKeySchema state name keys values
    pure {plan with
      operations := plan.operations ++ [
        .dup, .indexPath slot false (← nativePathKeys keys), .pushFields schema values false, .member,
        .popeq (.bitExpr (.ref destination))]
      reads := plan.reads ++ [{name := destination, ty := .bool}]}
  | .memberRecordMap name destination values parentKeys => do
    let (slot, schema) ← anyRecordMapKeySchema state name values parentKeys
    pure {plan with
      operations := plan.operations ++ [
        .dup, .indexPath slot false (← nativePathKeys parentKeys),
        .pushFields schema values false, .member,
        .popeq (.bitExpr (.ref destination))]
      reads := plan.reads ++ [{name := destination, ty := .bool}]}
  | .setInsertRecord name keys values => do
    let (slot, schema) ← recordSetKeySchema state name keys values
    pure {plan with operations := plan.operations ++
      (← recordSetInsertOps slot (← nativePathKeys keys) schema values)}
  | .removeRecordSet name keys values => do
    let (slot, schema) ← recordSetKeySchema state name keys values
    pure {plan with operations := plan.operations ++ [
      .mapRemoveRecord slot schema (← nativePathKeys keys) values]}
  | .insertPath name keys ty value | .writePath name keys ty value => do
    let slot ← stateSlot state name
    let keys ← nativePathKeys keys
    let value ← match ty with
      | .foreign _ | .jubjubScalar | .jubjubPoint => storageWriteValue ty value
      | _ => pure (.push (← nativeAligned ty value) true)
    let operations ← pathWriteOps slot keys [value]
    pure {plan with operations := plan.operations ++ operations}
  | .writeCompositePath name keys type values => do
    let operations ← compositeWritePathOps state name keys type values
    pure {plan with operations := plan.operations ++ operations}
  | .numberedInsert name key advance => do
    let slot ← stateSlot state name
    let .mk ty expr := key
    let aligned ← nativeAligned ty expr
    pure {plan with operations := plan.operations ++ [.numberedInsert slot [] aligned advance]}
  | .counterBound name keys bound threshold => do
    let slot ← stateSlot state name
    resolveCounterState state name keys
    pure {plan with operations := plan.operations ++
      [.counterBound slot (← nativePathKeys keys) bound threshold]}
  | .counterAdjust name keys subtract amount => do
    let slot ← stateSlot state name
    resolveCounterState state name keys
    let alignedKeys ← nativePathKeys keys
    let operation := if subtract then Op.subImmediate amount else Op.addImmediate amount
    pure {plan with operations := plan.operations ++ [
      .indexPath slot true alignedKeys, operation, .insert (keys.length + 1)]}
  | .counterReset name keys => do
    let slot ← stateSlot state name
    resolveCounterState state name keys
    if keys.isEmpty then
      let value : Expr (.uint (2 ^ 64 - 1)) := .uint (2 ^ 64 - 1) 0
      pure {plan with operations := plan.operations ++ [
        .push (slotKey slot), .push (.counter value) true, .insert 1]}
    else
      let alignedKeys ← nativePathKeys keys
      let value : Expr (.uint (2 ^ 64 - 1)) := .uint (2 ^ 64 - 1) 0
      let operations ← pathWriteOps slot alignedKeys [.push (.counter value) true]
      pure {plan with operations := plan.operations ++ operations}
  | .emptyMapPath name keys => do
    pure {plan with operations := plan.operations ++ (← emptyMapOps state name keys)}
  | .setInsert name keys =>
    pure {plan with operations := plan.operations ++ (← setInsertOps state name keys)}

private theorem append_bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

/-- Accepted reads of a UInt Cell state the byte width of its type. -/
theorem appendEffect_uintCell_read_shape
    (state : List StateDecl) (name destination : String) (maximum : Nat)
    (before after : Plan)
    (accepted : appendEffect state (.readCell name destination (.uint maximum)) before = .ok after) :
    ∃ slot, after.operations = before.operations ++
      [.dup, .index slot, .popeq (storedAligned (.uint maximum)
        (.cast .native (.ref destination : Expr (.uint maximum))))] := by
  simp only [appendEffect, append_bind_ok] at accepted
  rcases accepted with ⟨slot, slotAccepted, value, valueAccepted, resultAccepted⟩
  have valueShape : value = .popeq (storedAligned (.uint maximum)
      (.cast .native (.ref destination : Expr (.uint maximum)))) := by
    change (Except.ok (.popeq (storedAligned (.uint maximum)
      (.cast .native (.ref destination : Expr (.uint maximum))))) :
      Except String Op) = .ok value at valueAccepted
    exact (Except.ok.inj valueAccepted).symm
  refine ⟨slot, ?_⟩
  simpa [valueShape] using
    (congrArg Plan.operations (Except.ok.inj resultAccepted)).symm

/-- Accepted writes of a UInt Cell store the value at its byte width. -/
theorem appendEffect_uintCell_write_shape
    (state : List StateDecl) (name : String) (maximum : Nat)
    (value : Expr (.uint maximum))
    (before after : Plan)
    (accepted : appendEffect state (.writeCell name (.uint maximum) value) before = .ok after) :
    ∃ slot, after.operations = before.operations ++
      [.push (slotKey slot),
        .push (storedAligned (.uint maximum) (.cast .native value)) true, .insert 1] := by
  simp only [appendEffect, append_bind_ok] at accepted
  rcases accepted with ⟨slot, slotAccepted, stored, storedAccepted, resultAccepted⟩
  have storedShape : stored = .push (storedAligned (.uint maximum) (.cast .native value)) true := by
    change (Except.ok (.push (storedAligned (.uint maximum) (.cast .native value)) true) :
      Except String Op) = .ok stored at storedAccepted
    exact (Except.ok.inj storedAccepted).symm
  refine ⟨slot, ?_⟩
  simpa [storedShape] using
    (congrArg Plan.operations (Except.ok.inj resultAccepted)).symm

def appendEffects (state : List StateDecl) (effects : List Effect)
    (initial : Plan) : Except String Plan :=
  effects.foldlM (fun plan effect => appendEffect state effect plan) initial

end Noctium.Backend.Impact
