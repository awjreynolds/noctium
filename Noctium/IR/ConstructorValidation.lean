import Noctium.IR.Contract
import Noctium.IR.LedgerValidation

namespace Noctium

open IR

def fitCell (state text : String) : Except String Unit :=
  let headers := maxCellBytes - maxOpaqueStringBytes
  if text.utf8ByteSize ≤ maxOpaqueStringBytes then pure ()
  else throw s!"{state} takes {text.utf8ByteSize + headers} bytes in a ledger cell, \
    the limit is {maxCellBytes} bytes"

private def constructorTypeOfValue : ConstructorValue → ConstructorType
  | .scalar (ty := ty) _ => .scalar ty
  | .opaqueStringParameter _ | .opaqueStringLiteral _ => .opaqueString

def maxConstructorParameters : Nat := 64

private def validateConstructorRecordFields (caps : Capabilities)
    (env : TypeEnv) (fields : List (String × Ty)) (values : List LedgerFieldExpr) :
    Except String Unit := do
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "constructor record field type mismatch"
  for value in values do
    match value with
    | .mk ty expression => do
      validateStateScalar caps ty
      expression.validate caps env

def IR.Constructor.validate
    (check : Effect → TypeEnv → Except String (List (String × Ty))) (caps : Capabilities) (states : List StateDecl)
    (constructor : Constructor) (span : SourceSpan) : Except Diagnostic Unit := do
  let parameterNames := constructor.parameters.map (·.name)
  unless uniqueNames parameterNames do
    throw {span, message := "duplicate constructor parameter"}
  if constructor.parameters.length > maxConstructorParameters then
    throw {span, message := "constructor parameter limit exceeded"}
  let projectionNames := constructor.parameters.flatMap fun parameter =>
    match parameter.type with
    | .aggregate _ _ projections => projections.map (·.name)
    | .scalar _ | .opaqueString => []
  unless uniqueNames projectionNames do
    throw {span, message := "duplicate constructor projection"}
  unless uniqueNames (parameterNames ++ projectionNames) do
    throw {span, message := "constructor projection conflicts with a parameter name"}
  for parameter in constructor.parameters do
    unless Types.validFieldName parameter.name do
      throw {span, message := s!"invalid constructor parameter '{parameter.name}'"}
    match parameter.type with
    | .scalar ty =>
      match ty.validate caps with
      | .error message => throw {span, message}
      | .ok _ => pure ()
    | .opaqueString => pure ()
    | .aggregate environment type projections => do
      unless (projections.map (·.index)).eraseDups.length == projections.length do
        throw {span, message := "duplicate constructor projection leaf index"}
      let leafTypes ← match ConstructorParameterType.checkedAggregateLeafTypes environment type with
        | .ok (_, leaves) => pure leaves
        | .error message => throw {span, message}
      for projection in projections do
        unless Types.validFieldName projection.name do
          throw {span, message := s!"invalid constructor projection '{projection.name}'"}
        let some expectedType := leafTypes[projection.index]? |
          throw {span, message := s!"constructor projection '{projection.name}' has an out-of-range leaf index"}
        unless projection.type == expectedType do
          throw {span, message := s!"constructor projection '{projection.name}' type does not match its aggregate leaf"}
        match projection.type.validate caps with
        | .error message => throw {span, message}
        | .ok _ => pure ()
  let scalarParameterEnvironment := constructor.parameters.filterMap fun parameter =>
    match parameter.type with
    | .scalar ty => some (parameter.name, ty)
    | .opaqueString => none
    | .aggregate _ _ _ => none
  let projectionEnvironment := constructor.parameters.flatMap fun parameter =>
    match parameter.type with
    | .aggregate _ _ projections => projections.map fun projection => (projection.name, projection.type)
    | .scalar _ | .opaqueString => []
  if let some witness := constructor.witness then
    unless Types.validFieldName witness.name && !(parameterNames ++ projectionNames).contains witness.name do
      throw {span, message := "invalid or duplicate constructor witness binding"}
    match witness.type.validate caps with
    | .error message => throw {span, message}
    | .ok _ => pure ()
  let scalarEnvironment := scalarParameterEnvironment ++ projectionEnvironment ++
    constructor.witness.toList.map fun witness => (witness.name, witness.type)
  let initializerNames := constructor.initializers.map (·.state)
  unless uniqueNames initializerNames do
    throw {span, message := "duplicate constructor state initializer"}
  if constructor.actions.length + constructor.mapInserts.length +
      constructor.counterIncrements.length +
      constructor.setInserts.length > 64 then
    throw {span, message := "constructor collection action limit exceeded"}
  if !constructor.actions.isEmpty && !constructor.mapInserts.isEmpty then
    throw {span, message := "ordered constructor Map actions cannot be mixed with legacy Map inserts"}
  if !constructor.counterIncrements.isEmpty && constructor.actions.any (fun action =>
      match action with
      | .step .. | .counterIncrement _ | .initializeCellFromCounter .. => true
      | _ => false) then
    throw {span, message :=
      "ordered constructor Counter actions cannot be mixed with legacy Counter increments"}
  for initializer in constructor.initializers do
    unless Types.validFieldName initializer.state do
      throw {span, message := s!"invalid constructor state name '{initializer.state}'"}
    let some state := states.find? (·.name == initializer.state)
      | throw {span, message := s!"constructor initializes unknown state '{initializer.state}'"}
    unless constructorTypeOfValue initializer.value == initializer.type do
      throw {span, message := s!"constructor initializer type mismatch for '{initializer.state}'"}
    match state.kind, initializer.type, initializer.value with
    | .cell stateTy, .scalar initializerTy, .scalar (ty := expressionTy) value => do
      unless stateTy == initializerTy && stateTy == expressionTy do
        throw {span := state.span, message := s!"constructor scalar type mismatch for '{initializer.state}'"}
      match value.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
    | .opaqueString, .opaqueString, .opaqueStringLiteral text =>
      if let .error message := fitCell initializer.state text then throw {span, message}
    | .opaqueString, .opaqueString, .opaqueStringParameter parameterName =>
      unless constructor.parameters.any (fun parameter =>
        parameter.name == parameterName && (match parameter.type with
          | .opaqueString => true
          | _ => false)) do
        throw {span, message := s!"unknown OpaqueString constructor parameter '{parameterName}'"}
    | .cell .opaqueString, .opaqueString, .opaqueStringLiteral text =>
      if let .error message := fitCell initializer.state text then throw {span, message}
    | .cell .opaqueString, .opaqueString, .opaqueStringParameter parameterName =>
      unless constructor.parameters.any (fun parameter =>
        parameter.name == parameterName && (match parameter.type with
          | .opaqueString => true
          | _ => false)) do
        throw {span, message := s!"unknown OpaqueString constructor parameter '{parameterName}'"}
    | _, _, _ =>
      throw {span := state.span, message := s!"constructor initializer does not match cell '{initializer.state}'"}
  for insertion in constructor.mapInserts do
    unless Types.validFieldName insertion.state do
      throw {span, message := s!"invalid constructor Map state name '{insertion.state}'"}
    let some state := states.find? (·.name == insertion.state)
      | throw {span, message := s!"constructor inserts into unknown Map '{insertion.state}'"}
    let .map keyTy valueTy := state.kind
      | throw {span := state.span, message := s!"constructor insert requires a Map '{insertion.state}'"}
    let .mk insertedKeyTy key := insertion.key
    unless insertedKeyTy == keyTy do
      throw {span := state.span, message := s!"constructor Map key type mismatch for '{insertion.state}'"}
    match key.validate caps scalarEnvironment with
    | .error message => throw {span, message}
    | .ok _ => pure ()
    unless insertion.valueType == valueTy do
      throw {span := state.span, message := s!"constructor Map value type mismatch for '{insertion.state}'"}
    match insertion.value.validate caps scalarEnvironment with
    | .error message => throw {span, message}
    | .ok _ => pure ()
  let mut orderedInitializerNames : List String := []
  let mut scalarEnvironment := scalarEnvironment
  for action in constructor.actions do
    match action with
    | .step effect guard => do
      match effect with
      | .require .. | .readCell .. | .readMap .. | .readMember ..
      | .counterAdjust _ [] true _ | .counterRead _ _ [] | .counterReset _ []
      | .listPushFront _ [] (.scalar _) [_]
      | .setInsert _ [_] | .removePath _ [_] | .memberPath _ _ [_] | .emptyMapPath _ [] => pure ()
      | _ => throw {span, message := "unsupported constructor operation"}
      for condition in guard do
        if let .error message := condition.validate caps scalarEnvironment then throw {span, message}
      match check effect scalarEnvironment with
      | .error message => throw {span, message}
      | .ok bindings =>
        for (name, ty) in bindings do
          if (scalarEnvironment.lookup name).isSome then throw {span, message := s!"state read shadows '{name}'"}
          scalarEnvironment := (name, ty) :: scalarEnvironment
    | .mapInsert insertion => do
      unless Types.validFieldName insertion.state do
        throw {span, message := s!"invalid constructor Map state name '{insertion.state}'"}
      let some state := states.find? (·.name == insertion.state)
        | throw {span, message := s!"constructor inserts into unknown Map '{insertion.state}'"}
      let .map keyTy valueTy := state.kind
        | throw {span := state.span, message := s!"constructor insert requires a Map '{insertion.state}'"}
      let .mk insertedKeyTy key := insertion.key
      unless insertedKeyTy == keyTy do
        throw {span := state.span, message := s!"constructor Map key type mismatch for '{insertion.state}'"}
      match key.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      unless insertion.valueType == valueTy do
        throw {span := state.span, message := s!"constructor Map value type mismatch for '{insertion.state}'"}
      match insertion.value.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      if let some guard := insertion.guard then
        match guard.validate caps scalarEnvironment with
        | .error message => throw {span, message}
        | .ok _ => pure ()
    | .initializeNestedMap stateName owner => do
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor inserts into unknown Map '{stateName}'"}
      unless destination.kind == .tree (.map (.bytes 32) (.map .native (.scalar .native))) do
        throw {span := destination.span, message := "constructor nested Map schema mismatch"}
      let .mk ownerTy ownerValue := owner
      unless ownerTy == .bytes 32 do
        throw {span, message := "constructor nested Map owner type mismatch"}
      match ownerValue.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
    | .insertNestedScalarMap stateName owner key valueType value => do
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor inserts into unknown Map '{stateName}'"}
      unless destination.kind == .tree (.map (.bytes 32) (.map .native (.scalar .native))) do
        throw {span := destination.span, message := "constructor nested Map schema mismatch"}
      let .mk ownerTy ownerValue := owner
      let .mk keyTy keyValue := key
      unless ownerTy == .bytes 32 && keyTy == .native && valueType == .native do
        throw {span, message := "constructor nested Map key or value type mismatch"}
      match ownerValue.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      match keyValue.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      match value.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
    | .merkleInsert name hash index => do
      let some state := states.find? (·.name == name)
        | throw {span, message := s!"unknown constructor MerkleTree '{name}'"}
      unless state.kind.merkleTreeDepth?.isSome do
        throw {span, message := "constructor insert requires a root MerkleTree"}
      if let .error message := hash.validate caps scalarEnvironment then
        throw {span, message}
      for position in index do
        if let .error message := position.validate caps scalarEnvironment then
          throw {span, message}
    | .counterIncrement increment => do
      unless Types.validFieldName increment.state do
        throw {span, message := s!"invalid constructor Counter state name '{increment.state}'"}
      let some state := states.find? (·.name == increment.state)
        | throw {span, message := s!"constructor increments unknown Counter '{increment.state}'"}
      unless state.kind == .tree .counter do
        throw {span := state.span, message := s!"constructor increment requires a root Counter '{increment.state}'"}
      match increment.amount.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      if let some guard := increment.guard then
        match guard.validate caps scalarEnvironment with
        | .error message => throw {span, message}
        | .ok _ => pure ()
    | .initializeCellFromCounter stateName counterName => do
      unless Types.validFieldName stateName do
        throw {span, message := s!"invalid constructor state name '{stateName}'"}
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor initializes unknown state '{stateName}'"}
      unless destination.kind == .cell (.uint (2 ^ 64 - 1)) do
        throw {span := destination.span, message := s!"counter snapshot requires a UInt64 Cell '{stateName}'"}
      if initializerNames.contains stateName || orderedInitializerNames.contains stateName then
        throw {span, message := s!"duplicate constructor state initializer for '{stateName}'"}
      orderedInitializerNames := stateName :: orderedInitializerNames
      unless Types.validFieldName counterName do
        throw {span, message := s!"invalid constructor Counter state name '{counterName}'"}
      let some source := states.find? (·.name == counterName)
        | throw {span, message := s!"constructor reads unknown Counter '{counterName}'"}
      unless source.kind == .tree .counter do
        throw {span := source.span, message := s!"counter snapshot requires a root Counter '{counterName}'"}
    | .initializeCellFromMapMember initializer => do
      unless Types.validFieldName initializer.state do
        throw {span, message := s!"invalid constructor state name '{initializer.state}'"}
      let some destination := states.find? (·.name == initializer.state)
        | throw {span, message := s!"constructor initializes unknown state '{initializer.state}'"}
      unless destination.kind == .cell .bool && destination.sealed do
        throw {span := destination.span, message :=
          s!"Map membership constructor initialization requires a sealed Bool cell '{initializer.state}'"}
      if initializerNames.contains initializer.state || orderedInitializerNames.contains initializer.state then
        throw {span, message := s!"duplicate constructor state initializer for '{initializer.state}'"}
      orderedInitializerNames := initializer.state :: orderedInitializerNames
      unless Types.validFieldName initializer.map do
        throw {span, message := s!"invalid constructor Map state name '{initializer.map}'"}
      let some source := states.find? (·.name == initializer.map)
        | throw {span, message := s!"constructor reads unknown Map '{initializer.map}'"}
      let .map keyTy _ := source.kind
        | throw {span := source.span, message := s!"constructor membership read requires a Map '{initializer.map}'"}
      let .mk readKeyTy key := initializer.key
      unless readKeyTy == keyTy do
        throw {span := source.span, message := s!"constructor Map key type mismatch for '{initializer.map}'"}
      match key.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
    | .initializeRecordCell stateName fields => do
      unless Types.validFieldName stateName do
        throw {span, message := s!"invalid constructor state name '{stateName}'"}
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor initializes unknown state '{stateName}'"}
      let .tree (.composite environment type) := destination.kind
        | throw {span := destination.span, message :=
          s!"constructor record initializer requires a root record Cell '{stateName}'"}
      let checkedFields ← match LedgerValueType.cellRecordFields environment type with
        | .ok checkedFields => pure checkedFields
        | .error message => throw {span := destination.span, message}
      match validateConstructorRecordFields caps scalarEnvironment checkedFields fields with
      | .error message => throw {span := destination.span, message}
      | .ok _ => pure ()
      if initializerNames.contains stateName || orderedInitializerNames.contains stateName then
        throw {span, message := s!"duplicate constructor state initializer for '{stateName}'"}
      orderedInitializerNames := stateName :: orderedInitializerNames
    | .insertRecordKeyMap insertion => do
      let stateName := insertion.state
      unless Types.validFieldName stateName do
        throw {span, message := s!"invalid constructor Map state name '{stateName}'"}
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor inserts into unknown Map '{stateName}'"}
      let (keyEnvironment, keyType) ← match destination.kind, insertion.value with
        | .tree (.recordMapKey environment type valueTy), .scalar actualTy value => do
          unless actualTy == valueTy do
            throw {span := destination.span, message :=
              s!"constructor Map value type mismatch for '{stateName}'"}
          match value.validate caps scalarEnvironment with
          | .error message => throw {span, message}
          | .ok _ => pure ()
          pure (environment, type)
        | .tree (.recordMapComposite keyEnvironment keyType valueEnvironment valueType),
            .record actualType fields => do
          unless actualType == valueType do
            throw {span := destination.span, message :=
              s!"constructor record Map value type mismatch for '{stateName}'"}
          let checkedFields ← match LedgerValueType.ledgerRecordFields
              valueEnvironment valueType with
            | .ok checkedFields => pure checkedFields
            | .error message => throw {span := destination.span, message}
          match validateConstructorRecordFields caps scalarEnvironment checkedFields fields with
          | .error message => throw {span, message}
          | .ok _ => pure ()
          pure (keyEnvironment, keyType)
        | .tree (.recordMapKey ..), .record .. =>
          throw {span := destination.span, message :=
            s!"constructor record Map value shape mismatch for '{stateName}'"}
        | .tree (.recordMapComposite ..), .scalar .. =>
          throw {span := destination.span, message :=
            s!"constructor record Map value shape mismatch for '{stateName}'"}
        | _, _ =>
          throw {span := destination.span, message :=
            s!"constructor fields insert requires a root record-key Map '{stateName}'"}
      let checkedFields ← match LedgerValueType.recordMapKeyFields keyEnvironment keyType with
        | .ok checkedFields => pure checkedFields
        | .error message => throw {span := destination.span, message}
      match validateConstructorRecordFields caps scalarEnvironment checkedFields insertion.fields with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      if let some guard := insertion.guard then
        match guard.validate caps scalarEnvironment with
        | .error message => throw {span, message}
        | .ok _ => pure ()
    | .insertRecordMap stateName key fields guard => do
      unless Types.validFieldName stateName do
        throw {span, message := s!"invalid constructor Map state name '{stateName}'"}
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor inserts into unknown Map '{stateName}'"}
      let .tree (.map keyTy (.composite environment type)) := destination.kind
        | throw {span := destination.span, message :=
          s!"constructor record insert requires a Bytes32 Map of records '{stateName}'"}
      unless keyTy == .bytes 32 do
        throw {span := destination.span, message :=
          s!"constructor record Map key must be Bytes32 for '{stateName}'"}
      let .mk insertedKeyTy keyValue := key
      unless insertedKeyTy == keyTy do
        throw {span := destination.span, message :=
          s!"constructor Map key type mismatch for '{stateName}'"}
      match keyValue.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      let checkedFields ← match LedgerValueType.mapRecordFields environment type with
        | .ok checkedFields => pure checkedFields
        | .error message => throw {span := destination.span, message}
      match validateConstructorRecordFields caps scalarEnvironment checkedFields fields with
      | .error message => throw {span := destination.span, message}
      | .ok _ => pure ()
      if let some guard := guard then
        match guard.validate caps scalarEnvironment with
        | .error message => throw {span, message}
        | .ok _ => pure ()
    | .insertRecordSet stateName fields guard => do
      unless Types.validFieldName stateName do
        throw {span, message := s!"invalid constructor Set state name '{stateName}'"}
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor inserts into unknown Set '{stateName}'"}
      let .tree (.recordSet environment type) := destination.kind
        | throw {span := destination.span, message :=
          s!"constructor record insert requires a root record Set '{stateName}'"}
      let checkedFields ← match LedgerValueType.recordSetKeyFields environment type with
        | .ok checkedFields => pure checkedFields
        | .error message => throw {span := destination.span, message}
      match validateConstructorRecordFields caps scalarEnvironment checkedFields fields with
      | .error message => throw {span := destination.span, message}
      | .ok _ => pure ()
      if let some guard := guard then
        match guard.validate caps scalarEnvironment with
        | .error message => throw {span, message}
        | .ok _ => pure ()
    | .pushRecordList stateName fields guard => do
      unless Types.validFieldName stateName do
        throw {span, message := s!"invalid constructor List state name '{stateName}'"}
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor pushes to unknown List '{stateName}'"}
      let .tree (.«list» environment (.structure recordType)) := destination.kind
        | throw {span := destination.span, message :=
          s!"constructor pushFront requires a root record List '{stateName}'"}
      let checkedFields ← match LedgerValueType.listElementFields environment (.structure recordType) with
        | .ok checkedFields => pure checkedFields
        | .error message => throw {span := destination.span, message}
      match validateConstructorRecordFields caps scalarEnvironment checkedFields fields with
      | .error message => throw {span := destination.span, message}
      | .ok _ => pure ()
      if let some guard := guard then
        match guard.validate caps scalarEnvironment with
        | .error message => throw {span, message}
        | .ok _ => pure ()
  for increment in constructor.counterIncrements do
    unless Types.validFieldName increment.state do
      throw {span, message := s!"invalid constructor Counter state name '{increment.state}'"}
    let some state := states.find? (·.name == increment.state)
      | throw {span, message := s!"constructor increments unknown Counter '{increment.state}'"}
    unless state.kind == .tree .counter do
      throw {span := state.span, message := s!"constructor increment requires a root Counter '{increment.state}'"}
    match increment.amount.validate caps scalarEnvironment with
    | .error message => throw {span, message}
    | .ok _ => pure ()
    if let some guard := increment.guard then
      match guard.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
  for insertion in constructor.setInserts do
    unless Types.validFieldName insertion.name do
      throw {span, message := s!"invalid constructor Set state name '{insertion.name}'"}
    let some state := states.find? (·.name == insertion.name)
      | throw {span, message := s!"constructor inserts into unknown Set '{insertion.name}'"}
    let .tree (.set keyTy) := state.kind
      | throw {span := state.span, message := s!"constructor insert requires a root Set '{insertion.name}'"}
    let .mk insertedKeyTy key := insertion.key
    unless insertedKeyTy == keyTy do
      throw {span := state.span, message := s!"constructor Set key type mismatch for '{insertion.name}'"}
    match key.validate caps scalarEnvironment with
    | .error message => throw {span, message}
    | .ok _ => pure ()
    if let some guard := insertion.guard then
      match guard.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()

end Noctium
