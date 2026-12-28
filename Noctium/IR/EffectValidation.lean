import Noctium.IR.Contract
import Noctium.IR.LedgerValidation

namespace Noctium

private def requireStateInternal (decls : List StateDecl) (name : String)
    (kind : StateKind) : Except String Unit :=
  match decls.find? (·.name == name) with
  | none => .error s!"unknown state '{name}'"
  | some {kind := .opaqueString, ..} =>
    .error "OpaqueString constructor metadata cannot be read or written by entrypoints"
  | some decl => if decl.kind == kind then pure () else .error s!"state type mismatch for '{name}'"

/-- Expose the existing typed state-name check to verification proofs. -/
def Entrypoint.requireState (decls : List StateDecl) (name : String)
    (kind : StateKind) : Except String Unit :=
  requireStateInternal decls name kind

/-- A successful production state-name check identifies the declared state
and proves its stored kind equals the requested kind. -/
theorem Entrypoint.requireState_succeeded (decls : List StateDecl) (name : String)
    (kind : StateKind)
    (success : Entrypoint.requireState decls name kind = .ok ()) :
    ∃ declaration, decls.find? (fun item => item.name == name) = some declaration ∧
      (declaration.kind == kind) = true := by
  unfold Entrypoint.requireState requireStateInternal at success
  cases found : decls.find? (fun item => item.name == name) with
  | none => simp [found] at success
  | some declaration =>
    cases declaration with
    | mk declarationName storedKind sealed span =>
      cases storedKind with
      | opaqueString => simp [found] at success
      | cell ty =>
        cases matching : (StateKind.cell ty == kind) with
        | false => simp [found, matching] at success
        | true =>
          exact ⟨_, rfl, matching⟩
      | map keyTy valueTy =>
        cases matching : (StateKind.map keyTy valueTy == kind) with
        | false => simp [found, matching] at success
        | true =>
          exact ⟨_, rfl, matching⟩
      | tree schema =>
        cases matching : (StateKind.tree schema == kind) with
        | false => simp [found, matching] at success
        | true =>
          exact ⟨_, rfl, matching⟩
      | merkleTree depth =>
        cases matching : (StateKind.merkleTree depth == kind) with
        | false => simp [found, matching] at success
        | true =>
          exact ⟨_, rfl, matching⟩
      | historicMerkleTree depth =>
        cases matching : (StateKind.historicMerkleTree depth == kind) with
        | false => simp [found, matching] at success
        | true =>
          exact ⟨_, rfl, matching⟩

private def resolveTreeState (decls : List StateDecl) (state : String)
    (keys : List PathKey) : Except String LedgerValueType := do
  let some decl := decls.find? (·.name == state) | throw s!"unknown tree state '{state}'"
  let .tree schema := decl.kind | throw s!"state '{state}' is not a recursive map"
  if keys.isEmpty then throw "nested map path must contain at least one key"
  if keys.length > 14 then throw s!"nested map path exceeds the native insertion depth for '{state}' (limit 14 keys)"
  schema.resolvePath keys

private def resolveRecordSetFields (decls : List StateDecl) (state : String)
    (keys : List PathKey) (values : List LedgerFieldExpr) : Except String (List (String × Ty)) := do
  let some declaration := decls.find? (·.name == state)
    | throw s!"unknown record Set '{state}'"
  let .tree schema := declaration.kind
    | throw s!"state '{state}' is not a recursive map"
  if keys.length > 13 then throw s!"record Set path exceeds the native insertion depth for '{state}' (limit 13 keys)"
  let selected ← if keys.isEmpty then pure schema else schema.resolvePath keys
  let .recordSet environment type := selected
    | throw s!"path does not select a typed record Set in '{state}'"
  let fields ← LedgerValueType.recordSetKeyFields environment type
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "record Set key field type mismatch"
  pure fields

private def resolveRecordMapSchema (decls : List StateDecl) (state : String)
    (parentKeys : List PathKey) : Except String LedgerValueType := do
  let some declaration := decls.find? (·.name == state)
    | throw s!"unknown record-key Map '{state}'"
  let .tree schema := declaration.kind
    | throw s!"state '{state}' is not a recursive map"
  if parentKeys.length > 13 then throw s!"record Map parent path exceeds the native insertion depth for '{state}' (limit 13 keys)"
  schema.resolvePath parentKeys

private def resolveRecordMap (decls : List StateDecl) (state : String)
    (values : List LedgerFieldExpr) (parentKeys : List PathKey) :
    Except String (Types.CompositeEnv × List (String × Ty) × Ty) := do
  let .recordMapKey environment type valueTy ← resolveRecordMapSchema decls state parentKeys
    | throw s!"path does not select a scalar-valued record-key Map in '{state}'"
  let fields ← LedgerValueType.recordMapKeyFieldsAtDepth environment type parentKeys.length
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "record Map key field type mismatch"
  pure (environment, fields, valueTy)

private def resolveAnyRecordMapKeyFields (decls : List StateDecl) (state : String)
    (values : List LedgerFieldExpr) (parentKeys : List PathKey) :
    Except String (List (String × Ty)) := do
  let selected ← resolveRecordMapSchema decls state parentKeys
  let fields ← match selected with
    | .recordMapKey environment type _ | .recordMapComposite environment type _ _ =>
      LedgerValueType.recordMapKeyFieldsAtDepth environment type parentKeys.length
    | _ => throw s!"path does not select a record-key Map in '{state}'"
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "record Map key field type mismatch"
  pure fields

private def resolveRecordMapCompositeKey (decls : List StateDecl) (state : String)
    (values : List LedgerFieldExpr) (parentKeys : List PathKey) :
    Except String (Types.CompositeEnv × Types.CompositeType × List (String × Ty)) := do
  let selected ← resolveRecordMapSchema decls state parentKeys
  let .recordMapComposite environment type _ _ := selected
    | throw s!"path does not select a composite-valued record-key Map in '{state}'"
  let fields ← LedgerValueType.recordMapKeyFieldsAtDepth environment type parentKeys.length
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "record Map key field type mismatch"
  pure (environment, type, fields)

private def resolveRecordMapCompositeValue (decls : List StateDecl) (state : String)
    (parentKeys : List PathKey) :
    Except String (Types.CompositeEnv × Types.CompositeType × List (String × Ty)) := do
  let selected ← resolveRecordMapSchema decls state parentKeys
  let .recordMapComposite _ _ environment type := selected
    | throw s!"path does not select a composite-valued record-key Map in '{state}'"
  let fields ← LedgerValueType.mapRecordFields environment type
  pure (environment, type, fields)

private def resolveMerkleTreePath (decls : List StateDecl) (state : String)
    (keys : List PathKey) : Except String (Nat × Bool) := do
  let some decl := decls.find? (·.name == state) | throw s!"unknown MerkleTree state '{state}'"
  let .tree schema := decl.kind | throw s!"state '{state}' is not a recursive tree"
  (schema.merkleTreePathConfig keys).mapError fun reason => s!"storage path '{state}': {reason}"

private def resolveListState (decls : List StateDecl) (state : String)
    (keys : List PathKey) :
    Except String (Types.CompositeEnv × Types.CompositeType × List (String × Ty)) := do
  let some decl := decls.find? (·.name == state) | throw s!"unknown list state '{state}'"
  let .tree schema := decl.kind | throw s!"state '{state}' is not a recursive tree"
  (schema.listPath keys).mapError fun reason => s!"storage path '{state}': {reason}"

private def validateCounterEffect (decls : List StateDecl) (state : String)
    (keys : List PathKey) : Except String Unit := do
  let some decl := decls.find? (·.name == state) | throw s!"unknown tree state '{state}'"
  let .tree schema := decl.kind | throw s!"state '{state}' is not a recursive tree"
  (schema.counterPath keys).mapError fun reason => s!"storage path '{state}': {reason}"

/-- Validate one effect's declaration and typed expression operands using the
same cases and checks used by entrypoint admission. -/
def Entrypoint.validateEffectBindings (caps : Capabilities) (decls : List StateDecl)
    (effect : Effect) (env : TypeEnv) : Except String (List (String × Ty)) := do
  match effect with
  | .readCell state destination ty =>
    Entrypoint.requireState decls state (.cell ty)
    pure [(destination, ty)]
  | .readMap state destination keyTy valueTy key =>
    if !caps.stateMaps then throw "target lacks state maps"
    Entrypoint.requireState decls state (.map keyTy valueTy)
    key.validate caps env
    pure [(destination, valueTy)]
  | .readMember state destination keyTy valueTy key =>
    if !caps.stateMaps then throw "target lacks state maps"
    Entrypoint.requireState decls state (.map keyTy valueTy)
    key.validate caps env
    pure [(destination, .bool)]
  | .readRecordMap state destination valueTy values parentKeys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let (_, fields, foundValueTy) ← resolveRecordMap decls state values parentKeys
    unless foundValueTy == valueTy do throw "record Map value type mismatch"
    for key in parentKeys do key.validate caps env
    for (_, ty) in fields do ty.validate caps
    for value in values do match value with
      | .mk ty expression => ty.validate caps; expression.validate caps env
    pure [(destination, valueTy)]
  | .readRecordMapComposite state _destination valueType values destinations parentKeys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let (_, _, keyFields) ← resolveRecordMapCompositeKey decls state values parentKeys
    let (_, foundValueType, valueFields) ←
      resolveRecordMapCompositeValue decls state parentKeys
    unless foundValueType == valueType do throw "record Map value type mismatch"
    for key in parentKeys do key.validate caps env
    for (_, ty) in keyFields ++ valueFields do ty.validate caps
    for value in values do match value with
      | .mk ty expression => ty.validate caps; expression.validate caps env
    unless destinations.map Prod.snd == valueFields.map Prod.snd do
      throw "record Map read destination field type mismatch"
    pure destinations
  | .memberRecordMap state destination values parentKeys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let fields ← resolveAnyRecordMapKeyFields decls state values parentKeys
    for key in parentKeys do key.validate caps env
    for (_, ty) in fields do ty.validate caps
    for value in values do match value with
      | .mk ty expression => ty.validate caps; expression.validate caps env
    pure [(destination, .bool)]
  | .readContractAddress destination => do
    (.bytes 32 : Ty).validate caps
    pure [(destination, .bytes 32)]
  | .require condition =>
    condition.validate caps env
    pure []
  | .claimContractCall address entryPointHash commitment => do
    address.validate caps env
    entryPointHash.validate caps env
    commitment.validate caps env
    pure []
  | .shielded action nonce color amount address => do
    nonce.validate caps env
    color.validate caps env
    amount.validate caps env
    address.validate caps env
    match action with
    | .receive | .input => pure ()
    | .output isContract => isContract.validate caps env
    pure []
  | .claimShielded _ digest => do
    digest.validate caps env
    pure []
  | .mintShielded domain amount | .mintUnshielded domain amount => do
    domain.validate caps env
    amount.validate caps env
    pure []
  | .incUnshieldedInputs color amount isUnshielded
  | .incUnshieldedOutputs color amount isUnshielded => do
    color.validate caps env
    amount.validate caps env
    isUnshielded.validate caps env
    pure []
  | .claimUnshieldedCoinSpend color amount isUnshielded isContract recipient => do
    color.validate caps env
    amount.validate caps env
    isUnshielded.validate caps env
    isContract.validate caps env
    recipient.validate caps env
    pure []
  | .requireContractCaller address => do
    address.validate caps env
    pure []
  | .checkpoint => pure []
  | .readCaller destinations => do
    (.bytes 32 : Ty).validate caps
    pure destinations.types
  | .readTokenBalance destination color isUnshielded query => do
    color.validate caps env
    isUnshielded.validate caps env
    match query with
    | .exact => pure ()
    | .compare _ limit => limit.validate caps env
    pure [(destination, query.resultType)]
  | .blockTimeCompare destination _ deadline => do
    deadline.validate caps env
    pure [(destination, .bool)]
  | .emitEvent _ payload =>
    payload.validate caps env
    pure []
  | .writeCell state ty value =>
    Entrypoint.requireState decls state (.cell ty)
    value.validate caps env
    pure []
  | .writeMap state keyTy valueTy key value =>
    if !caps.stateMaps then throw "target lacks state maps"
    Entrypoint.requireState decls state (.map keyTy valueTy)
    key.validate caps env
    value.validate caps env
    pure []
  | .writeRecordMap state values valueTy value parentKeys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let (_, fields, foundValueTy) ← resolveRecordMap decls state values parentKeys
    unless foundValueTy == valueTy do throw "record Map value type mismatch"
    for key in parentKeys do key.validate caps env
    for (_, ty) in fields do ty.validate caps
    for field in values do match field with
      | .mk ty expression => ty.validate caps; expression.validate caps env
    valueTy.validate caps
    value.validate caps env
    pure []
  | .writeRecordMapComposite state valueType keyValues valueValues parentKeys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let (_, _, keyFields) ← resolveRecordMapCompositeKey decls state keyValues parentKeys
    let (_, foundValueType, valueFields) ←
      resolveRecordMapCompositeValue decls state parentKeys
    unless foundValueType == valueType do throw "record Map value type mismatch"
    unless valueFields.map Prod.snd == valueValues.map LedgerFieldExpr.ty do
      throw "record Map value field type mismatch"
    for key in parentKeys do key.validate caps env
    for (_, ty) in keyFields ++ valueFields do ty.validate caps
    for field in keyValues ++ valueValues do match field with
      | .mk ty expression => ty.validate caps; expression.validate caps env
    pure []
  | .removeRecordMap state values parentKeys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let fields ← resolveAnyRecordMapKeyFields decls state values parentKeys
    for key in parentKeys do key.validate caps env
    for (_, ty) in fields do ty.validate caps
    for field in values do match field with
      | .mk ty expression => ty.validate caps; expression.validate caps env
    pure []
  | .requireAbsent state keyTy key =>
    if !caps.stateMaps then throw "target lacks state maps"
    match decls.find? (·.name == state) with
    | some {kind := .map found _, ..} =>
      if found != keyTy then throw s!"state key type mismatch for '{state}'"
    | _ => throw s!"unknown map state '{state}'"
    key.validate caps env
    pure []
  | .readPath state destination keys valueTy => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let .scalar found ← resolveTreeState decls state keys
      | throw "nested map read must select a scalar value"
    unless found == valueTy do throw "nested map read value type mismatch"
    valueTy.validate caps
    pure [(destination, valueTy)]
  | .memberPath state destination keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some decl := decls.find? (·.name == state)
      | throw s!"unknown map or set state '{state}'"
    if let .map .. := decl.kind then
      throw s!"memberPath requires a tree state; use readMember for the map '{state}'"
    let some schema := decl.kind.pathSchema
      | throw s!"state '{state}' is not a map or set"
    discard ((schema.entryParent keys).mapError fun reason => s!"storage path '{state}': {reason}")
    pure [(destination, .bool)]
  | .memberRecordSet state destination keys values => do
    if !caps.stateMaps then throw "target lacks state maps"
    let fields ← resolveRecordSetFields decls state keys values
    for key in keys do key.validate caps env
    for (_, ty) in fields do ty.validate caps
    for value in values do
      match value with
      | .mk ty expression => do
        ty.validate caps
        expression.validate caps env
    pure [(destination, .bool)]
  | .mapIsEmpty state destination keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some decl := decls.find? (·.name == state)
      | throw s!"unknown map or set state '{state}'"
    (decl.kind.validateCollectionPath keys).mapError fun reason => s!"storage path '{state}': {reason}"
    pure [(destination, .bool)]
  | .mapSize state destination keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some decl := decls.find? (·.name == state)
      | throw s!"unknown map or set state '{state}'"
    (decl.kind.validateCollectionPath keys).mapError fun reason => s!"storage path '{state}': {reason}"
    pure [(destination, .uint (2 ^ 64 - 1))]
  | .counterRead state destination keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    validateCounterEffect decls state keys
    pure [(destination, .uint (2 ^ 64 - 1))]
  | .counterLessThan state destination keys threshold => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    validateCounterEffect decls state keys
    threshold.validate caps env
    pure [(destination, .bool)]
  | .numberedInsert state key _ => do
    if !caps.stateMaps then throw "target lacks state maps"
    let some decl := decls.find? (·.name == state) | throw "unknown NumberedSet"
    unless decl.kind == .tree (.numberedSet key.ty) do throw "NumberedSet key type mismatch"
    key.validate caps env
    pure []
  | .counterBound state keys _ threshold => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    validateCounterEffect decls state keys
    threshold.validate caps env
    pure []
  | .counterAdjust state keys _ amount => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    validateCounterEffect decls state keys
    amount.validate caps env
    pure []
  | .counterReset state keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    validateCounterEffect decls state keys
    pure []
  | .listLength state destination keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    discard (resolveListState decls state keys)
    pure [(destination, .uint (2 ^ 64 - 1))]
  | .listHead state _ keys type destinations => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let (_, foundType, fields) ← resolveListState decls state keys
    unless foundType == type do throw "list head record type mismatch"
    unless fields.map Prod.snd == destinations.map Prod.snd do
      throw "list head destination count mismatch"
    unless uniqueNames (destinations.map Prod.fst) do throw "duplicate list head destination"
    for (_, ty) in fields do ty.validate caps
    pure destinations
  | .listPushFront state keys type values => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let (_, foundType, fields) ← resolveListState decls state keys
    unless foundType == type do throw "list push record type mismatch"
    unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
      throw "list push record field type mismatch"
    for (_, ty) in fields do ty.validate caps
    for value in values do
      match value with
      | .mk ty expression => do
        ty.validate caps
        expression.validate caps env
    pure []
  | .listPopFront state keys | .listReset state keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    discard (resolveListState decls state keys)
    pure []
  | .merkleTreeIsFull state destination => do
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown MerkleTree state '{state}'"
    let some depth := declaration.kind.merkleTreeDepth?
      | throw s!"unknown MerkleTree state '{state}'"
    unless 2 ≤ depth && depth ≤ 32 do
      throw "MerkleTree depth must be between 2 and 32"
    pure [(destination, .bool)]
  | .merkleTreeCheckRoot state expected destination => do
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown MerkleTree state '{state}'"
    let some depth := declaration.kind.merkleTreeDepth?
      | throw s!"unknown MerkleTree state '{state}'"
    unless 2 ≤ depth && depth ≤ 32 do
      throw "MerkleTree depth must be between 2 and 32"
    expected.validate caps env
    pure [(destination, .bool)]
  | .merkleTreeInsertHash state hash => do
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown MerkleTree state '{state}'"
    let some depth := declaration.kind.merkleTreeDepth?
      | throw s!"unknown MerkleTree state '{state}'"
    unless 2 ≤ depth && depth ≤ 32 do
      throw "MerkleTree depth must be between 2 and 32"
    hash.validate caps env
    pure []
  | .merkleTreeInsertHashIndex state hash index => do
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown MerkleTree state '{state}'"
    let some depth := declaration.kind.merkleTreeDepth?
      | throw s!"unknown MerkleTree state '{state}'"
    unless 2 ≤ depth && depth ≤ 32 do
      throw "MerkleTree depth must be between 2 and 32"
    hash.validate caps env
    index.validate caps env
    pure []
  | .merkleTreeReset state => do
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown MerkleTree state '{state}'"
    let some depth := declaration.kind.merkleTreeDepth?
      | throw s!"unknown MerkleTree state '{state}'"
    unless 2 ≤ depth && depth ≤ 32 do
      throw "MerkleTree depth must be between 2 and 32"
    pure []
  | .merkleTreeResetHistory state => do
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown MerkleTree state '{state}'"
    let .historicMerkleTree depth := declaration.kind
      | throw "resetHistory requires a HistoricMerkleTree"
    unless 2 ≤ depth && depth ≤ 32 do
      throw "HistoricMerkleTree depth must be between 2 and 32"
    pure []
  | .merkleTreeIsFullAt state keys destination => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    discard (resolveMerkleTreePath decls state keys)
    pure [(destination, .bool)]
  | .merkleTreeCheckRootAt state keys expected destination => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    discard (resolveMerkleTreePath decls state keys)
    expected.validate caps env
    pure [(destination, .bool)]
  | .merkleTreeInsertHashAt state keys hash => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    discard (resolveMerkleTreePath decls state keys)
    hash.validate caps env
    pure []
  | .merkleTreeInsertHashIndexAt state keys hash index => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    discard (resolveMerkleTreePath decls state keys)
    hash.validate caps env
    index.validate caps env
    pure []
  | .merkleTreeResetAt state keys depth historic emptyHistory => do
    if !caps.stateMaps then throw "target lacks state maps"
    if emptyHistory && keys.isEmpty then
      throw "empty-history reset requires a nested HistoricMerkleTree"
    for key in keys do key.validate caps env
    let (foundDepth, foundHistoric) ← resolveMerkleTreePath decls state keys
    unless depth == foundDepth && historic == foundHistoric do
      throw "nested MerkleTree reset schema mismatch"
    if emptyHistory && !historic then
      throw "empty-history reset requires a HistoricMerkleTree"
    pure []
  | .merkleTreeResetHistoryAt state keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let (_, historic) ← resolveMerkleTreePath decls state keys
    unless historic do throw "resetHistory requires a HistoricMerkleTree"
    pure []
  | .insertPath state keys valueTy value
  | .writePath state keys valueTy value => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let .scalar found ← resolveTreeState decls state keys
      | throw "nested scalar write must select a scalar value"
    unless found == valueTy do throw "nested scalar write value type mismatch"
    value.validate caps env
    pure []
  | .readCompositePath state _ keys type destinations => do
    for key in keys do key.validate caps env
    let (compositeEnv, foundType) ← if keys.isEmpty then do
      let some declaration := decls.find? (·.name == state)
        | throw s!"unknown root composite Cell '{state}'"
      let .tree (.composite compositeEnv foundType) := declaration.kind
        | throw "root composite read must target a checked record Cell"
      pure (compositeEnv, foundType)
    else do
      if !caps.stateMaps then throw "target lacks state maps"
      let .composite compositeEnv foundType ← resolveTreeState decls state keys
        | throw "nested composite read must select a composite value"
      pure (compositeEnv, foundType)
    unless foundType == type do throw "nested composite read type mismatch"
    let fields ← if keys.isEmpty then
      LedgerValueType.cellRecordFields compositeEnv type
    else LedgerValueType.mapRecordFields compositeEnv type
    unless fields.map Prod.snd == destinations.map Prod.snd do
      throw "nested composite read destination count mismatch"
    unless uniqueNames (destinations.map Prod.fst) do throw "duplicate nested composite read destination"
    for (_, ty) in fields do ty.validate caps
    pure destinations
  | .writeCompositePath state keys type values => do
    for key in keys do key.validate caps env
    let fields ← if keys.isEmpty then do
      let some declaration := decls.find? (·.name == state)
        | throw s!"unknown root composite Cell '{state}'"
      let .tree (.composite compositeEnv foundType) := declaration.kind
        | throw "root composite write must target a checked record Cell"
      unless foundType == type do throw "nested composite write type mismatch"
      LedgerValueType.cellRecordFields compositeEnv type
    else do
      if !caps.stateMaps then throw "target lacks state maps"
      let .composite compositeEnv foundType ← resolveTreeState decls state keys
        | throw "nested composite write must select a composite value"
      unless foundType == type do throw "nested composite write type mismatch"
      LedgerValueType.mapRecordFields compositeEnv type
    unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
      throw "nested composite write field type mismatch"
    for (_, ty) in fields do ty.validate caps
    for value in values do
      match value with
      | .mk ty expression => do
        ty.validate caps
        expression.validate caps env
    pure []
  | .emptyMapPath state keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some decl := decls.find? (·.name == state)
      | throw s!"unknown map or set state '{state}'"
    (decl.kind.validateCollectionPath keys).mapError fun reason => s!"storage path '{state}': {reason}"
    pure []
  | .setInsert state keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some decl := decls.find? (·.name == state)
      | throw s!"unknown set state '{state}'"
    let some schema := decl.kind.pathSchema
      | throw s!"state '{state}' is not a set"
    let .set _ ← (schema.entryParent keys).mapError fun reason => s!"storage path '{state}': {reason}"
      | throw "set insertion path must select a Set"
    pure []
  | .setInsertRecord state keys values | .removeRecordSet state keys values => do
    if !caps.stateMaps then throw "target lacks state maps"
    let fields ← resolveRecordSetFields decls state keys values
    for key in keys do key.validate caps env
    for (_, ty) in fields do ty.validate caps
    for value in values do
      match value with
      | .mk ty expression => do
        ty.validate caps
        expression.validate caps env
    pure []
  | .removePath state keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some decl := decls.find? (·.name == state)
      | throw s!"unknown map or set state '{state}'"
    let some schema := decl.kind.pathSchema
      | throw s!"state '{state}' is not a map or set"
    (schema.removalPath keys).mapError fun reason => s!"storage path '{state}': {reason}"
    pure []

end Noctium
