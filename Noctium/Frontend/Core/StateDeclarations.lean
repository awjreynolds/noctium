import Noctium.Frontend.Core.Storage

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

namespace Frontend.Core.Internal

structure ContractState where
  coinState : List String
  schema : List (String × StateKind)
  nominalUIntCells : List (String × NominalUIntType)
  nominalFieldCells : List (String × NominalFieldType)
  nominalUIntLists : List (String × NominalUIntType)
  nominalCollections : List (String × CollectionNominals)
  contractRefState : List (String × Name)
  recordFieldTypes : List (String × List (String × CircuitSourceType))
  recordKeyFieldTypes : List (String × List (String × CircuitSourceType))
  merkleLeafTypes : List (String × MerkleLeafType)
  concreteSchema : List StateDecl
  constructorSyntax? : Option (TSyntax `nlstate)
  stateList : TSyntax `term

def readContractState (name : Ident) (states : TSyntaxArray `nlstate) : CommandElabM ContractState := do
    let expandedStates ← states.mapM fun state => do expandCoinState (← expandLedgerAggregate state)
    let states : TSyntaxArray `nlstate := expandedStates.map (·.1)
    let coinState := expandedStates.toList.filterMap (·.2)
    let mut stateTerms : Array (TSyntax `term) := #[]
    let mut schema : List (String × StateKind) := []
    let mut nominalUIntCells : List (String × NominalUIntType) := []
    let mut nominalFieldCells : List (String × NominalFieldType) := []
    let mut nominalUIntLists : List (String × NominalUIntType) := []
    let mut nominalCollections : List (String × CollectionNominals) := []
    let mut contractRefState : List (String × Name) := []
    let mut recordFieldTypes : List (String × List (String × CircuitSourceType)) := []
    let mut recordKeyFieldTypes : List (String × List (String × CircuitSourceType)) := []
    let mut merkleLeafTypes : List (String × MerkleLeafType) := []
    let mut concreteSchema : List StateDecl := []
    let fileMap ← getFileMap
    let mut declaredLines : List (String × Nat) := []
    let mut stateDeclarations : Array (TSyntax `nlstate) := #[]
    let mut constructorSyntax? : Option (TSyntax `nlstate) := none
    for state in states do
      match state with
      | `(nlstate| constructor from $_:ident entry $_:str)
      | `(nlstate| constructor($_:nlconstructorparam,*) where $_:nlconstructorinit* end) =>
        if constructorSyntax?.isSome then throwErrorAt state "duplicate constructor declaration"
        constructorSyntax? := some state
      | _ => stateDeclarations := stateDeclarations.push state
    for state in stateDeclarations do
      let merkle ← (merkleDeclaration? state).mapM fun (id, keys, spec, historic) => do
        let (depth, ty) ← readMerkleSpec spec
        let (kind, term) ← elaborateMerkleState keys depth historic
        pure (id, kind, term, ty)
      if let some (id, _, _, ty) := merkle then
        merkleLeafTypes := (id.getId.toString, ty) :: merkleLeafTypes
      let (id, kind, term) ← if let some (id, kind, term, _) := merkle then pure (id, kind, term) else match state with
        | `(nlstate| set $id:ident : Vector($length:num, $element:nltype)) => do
          let element ← readCircuitSourceType element
          unless element.type == .native && element.nominalUInt.isNone do
            throwErrorAt state "root Set vectors require Native elements"
          let length := length.getNat
          let (environment, compositeType, environmentTerm, compositeTypeTerm) ←
            checkedRootNativeVectorKeyLayout length state "Set vector"
          let valueSchema := LedgerValueType.recordSet environment compositeType
          let valueTerm ← `(Noctium.LedgerValueType.recordSet $environmentTerm $compositeTypeTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| set $id:ident : struct $record:ident { $recordFields:nlcompositefield* })
        | `(nlstate| sealed set $id:ident : struct $record:ident { $recordFields:nlcompositefield* }) => do
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), sourceFields) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          if sourceFields.any (fun (_, field) => field.contractRef.isSome) then
            throwErrorAt state "typed contract reference fields are unsupported for this ledger layout"
          if sourceFields.any (fun (_, field) => field.nominalUInt.isSome) then
            throwErrorAt state "nominal UInt record fields are unsupported for this ledger layout"
          match LedgerValueType.recordSetKeyFields environment compositeType with
          | .ok _ =>
            unless sourceFields.isEmpty do
              recordKeyFieldTypes := (id.getId.toString, sourceFields) :: recordKeyFieldTypes
            let valueSchema := LedgerValueType.recordSet environment compositeType
            let valueTerm ← `(Noctium.LedgerValueType.recordSet $environmentTerm $compositeTypeTerm)
            pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
          | .error message => throwErrorAt state message
        | `(nlstate| tree $id:ident : struct $record:ident { $recordFields:nlcompositefield* } => $valueType:nltype) => do
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), sourceKeys) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          unless sourceKeys.isEmpty do
            recordKeyFieldTypes := (id.getId.toString, sourceKeys) :: recordKeyFieldTypes
          match LedgerValueType.recordMapKeyFields environment compositeType with
          | .error message => throwErrorAt state message
          | .ok _ => pure ()
          let valueSource ← readCircuitSourceType valueType
          let valueTy := valueSource.type
          if let some interface := valueSource.contractRef then
            contractRefState := (id.getId.toString, interface) :: contractRefState
          if valueSource.nominalUInt.isSome then
            nominalCollections := (id.getId.toString, {scalarValue := valueSource.nominalUInt}) ::
              nominalCollections
          let valueSchema := LedgerValueType.recordMapKey environment compositeType valueTy
          let valueTerm ← `(Noctium.LedgerValueType.recordMapKey
            $environmentTerm $compositeTypeTerm $(← tyTerm valueTy))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : struct $keyRecord:ident { $keyFields:nlcompositefield* } =>
            struct $valueRecord:ident { $valueFields:nlcompositefield* }) => do
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((keyEnvironment, keyType, keyEnvironmentTerm, keyTypeTerm), sourceKeys) ←
            elaborateTypedLedgerRecord contractName keyRecord keyFields state
              _root_.Bool.false _root_.Bool.true
          let ((valueEnvironment, valueType, valueEnvironmentTerm, valueTypeTerm), sourceValues) ←
            elaborateTypedLedgerRecord contractName valueRecord valueFields state
              _root_.Bool.false _root_.Bool.true
          unless sourceKeys.isEmpty do
            recordKeyFieldTypes := (id.getId.toString, sourceKeys) :: recordKeyFieldTypes
          unless sourceValues.isEmpty do
            recordFieldTypes := (id.getId.toString, sourceValues) :: recordFieldTypes
          match LedgerValueType.recordMapKeyFields keyEnvironment keyType with
          | .error message => throwErrorAt state message
          | .ok _ => pure ()
          match LedgerValueType.mapRecordFields valueEnvironment valueType with
          | .error message => throwErrorAt state message
          | .ok _ => pure ()
          let valueSchema := LedgerValueType.recordMapComposite
            keyEnvironment keyType valueEnvironment valueType
          let valueTerm ← `(Noctium.LedgerValueType.recordMapComposite
            $keyEnvironmentTerm $keyTypeTerm $valueEnvironmentTerm $valueTypeTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| cell $id:ident : struct $record:ident { $recordFields:nlcompositefield* })
        | `(nlstate| sealed cell $id:ident : struct $record:ident { $recordFields:nlcompositefield* }) => do
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.true _root_.Bool.true
          if !fieldTypes.isEmpty then
            recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
          match LedgerValueType.cellRecordFields environment compositeType with
          | .ok _ => pure ()
          | .error message => throwErrorAt state message
          let valueSchema := LedgerValueType.composite environment compositeType
          let valueTerm ← `(Noctium.LedgerValueType.composite $environmentTerm $compositeTypeTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| sealed cell $id:ident : $ty:nltype) => do
          let sourceType ← readCircuitSourceType ty _root_.Bool.true _root_.Bool.true
          let t := sourceType.type
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntCells := nominalUIntCells ++ [(id.getId.toString, nominalUInt)]
          if let some nominalField := sourceType.nominalField then
            nominalFieldCells := (id.getId.toString, nominalField) :: nominalFieldCells
          if let some interface := sourceType.contractRef then
            contractRefState := (id.getId.toString, interface) :: contractRefState
          if t == .opaqueString then
            pure (id, StateKind.opaqueString, ← `(Noctium.StateKind.opaqueString))
          else
            pure (id, StateKind.cell t, ← `(Noctium.StateKind.cell $(← tyTerm t)))
        | `(nlstate| cell $id:ident : $ty:nltype) => do
          let sourceType ← readCircuitSourceType ty _root_.Bool.true _root_.Bool.true
          let t := sourceType.type
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntCells := nominalUIntCells ++ [(id.getId.toString, nominalUInt)]
          if let some nominalField := sourceType.nominalField then
            nominalFieldCells := (id.getId.toString, nominalField) :: nominalFieldCells
          if let some interface := sourceType.contractRef then
            contractRefState := (id.getId.toString, interface) :: contractRefState
          pure (id, StateKind.cell t, ← `(Noctium.StateKind.cell $(← tyTerm t)))
        | `(nlstate| map $id:ident : Vector($length:num, $element:nltype) =>
            struct $record:ident { $recordFields:nlcompositefield* }) => do
          let elementSource ← readCircuitSourceType element
          unless elementSource.type == .native && elementSource.nominalUInt.isNone do
            throwErrorAt state "root Map vector keys require Native elements"
          let length := length.getNat
          let (keyEnvironment, keyType, keyEnvironmentTerm, keyTypeTerm) ←
            checkedRootNativeVectorKeyLayout length state "Map vector key"
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((valueEnvironment, valueType, valueEnvironmentTerm, valueTypeTerm),
              sourceValues) ← elaborateTypedLedgerRecord contractName record recordFields state
                _root_.Bool.false _root_.Bool.true
          unless sourceValues.isEmpty do
            recordFieldTypes := (id.getId.toString, sourceValues) :: recordFieldTypes
          match LedgerValueType.mapRecordFields valueEnvironment valueType with
          | .ok _ => pure ()
          | .error message => throwErrorAt state message
          let valueSchema := LedgerValueType.recordMapComposite
            keyEnvironment keyType valueEnvironment valueType
          let valueTerm ← `(Noctium.LedgerValueType.recordMapComposite
            $keyEnvironmentTerm $keyTypeTerm $valueEnvironmentTerm $valueTypeTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| map $id:ident : Vector($length:num, $element:nltype) => $valueType:nltype) => do
          let elementSource ← readCircuitSourceType element
          unless elementSource.type == .native && elementSource.nominalUInt.isNone do
            throwErrorAt state "root Map vector keys require Native elements"
          let length := length.getNat
          let (environment, compositeType, environmentTerm, compositeTypeTerm) ←
            checkedRootNativeVectorKeyLayout length state "Map vector key"
          let valueSource ← readCircuitSourceType valueType
          let valueTy := valueSource.type
          if let some interface := valueSource.contractRef then
            contractRefState := (id.getId.toString, interface) :: contractRefState
          if valueSource.nominalUInt.isSome then
            nominalCollections := (id.getId.toString, {scalarValue := valueSource.nominalUInt}) ::
              nominalCollections
          let valueSchema := LedgerValueType.recordMapKey environment compositeType valueTy
          let valueTerm ← `(Noctium.LedgerValueType.recordMapKey
            $environmentTerm $compositeTypeTerm $(← tyTerm valueTy))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| sealed map $id:ident : $key:nltype => $value:nltype)
        | `(nlstate| map $id:ident : $key:nltype => $value:nltype) => do
          let key ← readCollectionScalarSourceType key _root_.Bool.true
          let value ← readCollectionScalarSourceType value _root_.Bool.true
          if value.type == .opaqueString then
            throwErrorAt state s!"Map '{id.getId}' does not support OpaqueString values.\nhelp: Use 'tree {id.getId} : Bytes32 => OpaqueString' for text under Bytes32 keys."
          let nominal : CollectionNominals := {
            pathKeys := [key.nominalUInt]
            pathFieldKeys := [key.nominalField]
            scalarValue := value.nominalUInt
            scalarFieldValue := value.nominalField}
          unless nominal.isEmpty do
            nominalCollections := (id.getId.toString, nominal) :: nominalCollections
          pure (id, StateKind.map key.type value.type,
            ← `(Noctium.StateKind.map $(← tyTerm key.type) $(← tyTerm value.type)))
        | `(nlstate| sealed counter $id:ident) =>
          pure (id, StateKind.tree .counter,
            ← `(Noctium.StateKind.tree Noctium.LedgerValueType.counter))
        | `(nlstate| sealed set $id:ident : $key:nltype)
        | `(nlstate| set $id:ident : $key:nltype) => do
          if let some (recordSchema, term, fieldTypes) ← importedRecordSetSchema? key then
            unless fieldTypes.isEmpty do
              recordKeyFieldTypes := (id.getId.toString, fieldTypes) :: recordKeyFieldTypes
            pure (id, StateKind.tree recordSchema, ← `(Noctium.StateKind.tree $term))
          else
            let memberSource ← readCollectionScalarSourceType key _root_.Bool.true
            let nominal : CollectionNominals := {
              pathKeys := [memberSource.nominalUInt]
              pathFieldKeys := [memberSource.nominalField]}
            unless nominal.isEmpty do
              nominalCollections := (id.getId.toString, nominal) :: nominalCollections
            let keyTy := memberSource.type
            pure (id, StateKind.tree (.set keyTy), ← `(Noctium.StateKind.tree
              (Noctium.LedgerValueType.set $(← tyTerm keyTy))))
        | `(nlstate| sealed $listKind:ident $id:ident : $element:nltype) => do
          unless listKind.getId.toString == "list" do
            throwErrorAt listKind "expected a sealed scalar List declaration"
          let sourceType ← readCircuitSourceType element _root_.Bool.false _root_.Bool.true
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntLists := nominalUIntLists ++ [(id.getId.toString, nominalUInt)]
          if let some interface := sourceType.contractRef then
            contractRefState := (id.getId.toString, interface) :: contractRefState
          let (kind, term) ← elaborateScalarListDecl [] sourceType.type
          pure (id, kind, term)
        | `(nlstate| tree $id:ident : $key:nltype => Set $memberType:nltype) => do
          let mapKey ← readCollectionScalarSourceType key
          let mapKeyTy := mapKey.type
          let mapKeyTerm ← tyTerm mapKeyTy
          if let some (memberSchema, memberTerm, fieldTypes) ←
              importedRecordSetSchema? memberType then
            unless fieldTypes.isEmpty do
              recordKeyFieldTypes := (id.getId.toString, fieldTypes) :: recordKeyFieldTypes
            let nominal : CollectionNominals := {pathKeys := [mapKey.nominalUInt]}
            unless nominal.isEmpty do
              nominalCollections := (id.getId.toString, nominal) :: nominalCollections
            let valueSchema := LedgerValueType.map mapKeyTy memberSchema
            let valueTerm ← `(Noctium.LedgerValueType.map $mapKeyTerm $memberTerm)
            pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
          else
            let memberSource ← readCollectionScalarSourceType memberType
            let nominal : CollectionNominals := {
              pathKeys := [mapKey.nominalUInt, memberSource.nominalUInt]}
            unless nominal.isEmpty do
              nominalCollections := (id.getId.toString, nominal) :: nominalCollections
            let memberTy := memberSource.type
            let memberTerm ← tyTerm memberTy
            let valueSchema := LedgerValueType.map mapKeyTy (.set memberTy)
            let valueTerm ← `(Noctium.LedgerValueType.map $mapKeyTerm
              (Noctium.LedgerValueType.set $memberTerm))
            pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => Set $memberType:nltype) => do
          let outer ← readCollectionScalarSourceType outer
          let inner ← readCollectionScalarSourceType inner
          let memberSource ← readCollectionScalarSourceType memberType
          let nominal : CollectionNominals := {
            pathKeys := [outer.nominalUInt, inner.nominalUInt, memberSource.nominalUInt]}
          unless nominal.isEmpty do
            nominalCollections := (id.getId.toString, nominal) :: nominalCollections
          let outerTy := outer.type
          let innerTy := inner.type
          let memberTy := memberSource.type
          let outerTerm ← tyTerm outerTy
          let innerTerm ← tyTerm innerTy
          let memberTerm ← tyTerm memberTy
          let valueSchema := LedgerValueType.map outerTy (.map innerTy (.set memberTy))
          let valueTerm ← `(Noctium.LedgerValueType.map $outerTerm
            (Noctium.LedgerValueType.map $innerTerm
              (Noctium.LedgerValueType.set $memberTerm)))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| numberedSet $id:ident : $sourceTy:nltype) => do
          let ty ← readTy sourceTy
          pure (id, StateKind.tree (.numberedSet ty),
            ← `(Noctium.StateKind.tree (Noctium.LedgerValueType.numberedSet $(← tyTerm ty))))
        | `(nlstate| counter $id:ident) =>
          pure (id, StateKind.tree .counter, ← `(Noctium.StateKind.tree Noctium.LedgerValueType.counter))
        | `(nlstate| tree $id:ident : $key:nltype => Counter) => do
          let keyTy ← readTy key
          let keyTerm ← tyTerm keyTy
          let valueSchema := LedgerValueType.map keyTy .counter
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree
            (Noctium.LedgerValueType.map $keyTerm Noctium.LedgerValueType.counter)))
        | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => Counter) => do
          let outerTy ← readTy outer
          let innerTy ← readTy inner
          let outerTerm ← tyTerm outerTy
          let innerTerm ← tyTerm innerTy
          let valueSchema := LedgerValueType.map outerTy (.map innerTy .counter)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree
            (Noctium.LedgerValueType.map $outerTerm
              (Noctium.LedgerValueType.map $innerTerm Noctium.LedgerValueType.counter))))
        | `(nlstate| tree $id:ident : $first:nltype => $second:nltype =>
            $third:nltype => $value:nltype) => do
          let firstTy ← readTy first
          let secondTy ← readTy second
          let thirdTy ← readTy third
          let valueTy ← readTy value
          unless firstTy == .bytes 32 && secondTy == .bytes 32 &&
              thirdTy == .bytes 32 && valueTy == .opaqueString do
            throwErrorAt state "three-key scalar trees currently support only Bytes32 => Bytes32 => Bytes32 => OpaqueString"
          let valueSchema := LedgerValueType.map firstTy
            (.map secondTy (.map thirdTy (.scalar valueTy)))
          let firstTerm ← tyTerm firstTy
          let secondTerm ← tyTerm secondTy
          let thirdTerm ← tyTerm thirdTy
          let valueTerm ← tyTerm valueTy
          let schemaTerm ← `(Noctium.LedgerValueType.map $firstTerm
            (Noctium.LedgerValueType.map $secondTerm
              (Noctium.LedgerValueType.map $thirdTerm
                (Noctium.LedgerValueType.scalar $valueTerm))))
          pure (id, StateKind.tree valueSchema,
            ← `(Noctium.StateKind.tree $schemaTerm))
        | `(nlstate| tree $id:ident : $key:nltype => struct $record:ident { $recordFields:nlcompositefield* }) => do
          let keyTy ← readTy key
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          if !fieldTypes.isEmpty then
            recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
          let valueSchema := LedgerValueType.map keyTy (.composite environment compositeType)
          let valueTerm ← `(Noctium.LedgerValueType.map $(← tyTerm keyTy)
            (Noctium.LedgerValueType.composite $environmentTerm $compositeTypeTerm))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $key:nltype => $value:nltype) => do
          let keyTy ← readTy key
          let valueTy ← readTy value
          unless keyTy == .bytes 32 && (valueTy == .opaqueBytes || valueTy == .opaqueString) do
            throwErrorAt state "single-key scalar trees currently support only Bytes32 => OpaqueBytes or OpaqueString"
          let valueSchema := LedgerValueType.map keyTy (.scalar valueTy)
          let valueTerm ← `(Noctium.LedgerValueType.map $(← tyTerm keyTy)
            (Noctium.LedgerValueType.scalar $(← tyTerm valueTy)))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => struct $record:ident { $recordFields:nlcompositefield* }) => do
          let outerTy ← readTy outer
          let innerTy ← readTy inner
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          if !fieldTypes.isEmpty then
            recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
          let valueSchema := LedgerValueType.map outerTy
            (.map innerTy (.composite environment compositeType))
          let outerTerm ← tyTerm outerTy
          let innerTerm ← tyTerm innerTy
          let valueTerm ← `(Noctium.LedgerValueType.map $outerTerm
            (Noctium.LedgerValueType.map $innerTerm
              (Noctium.LedgerValueType.composite $environmentTerm $compositeTypeTerm)))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $first:nltype => $second:nltype =>
            $tail:nlmapsettail) => do
          let firstTy ← readTy first
          let secondTy ← readTy second
          let (tailTypes, record, recordFields) ← readMapSetTail tail
          let keyTypes := [firstTy, secondTy] ++ tailTypes
          let some finalKey := keyTypes.getLast?
            | throwErrorAt state "nested record Set requires at least two Map keys"
          let contractName := (← getCurrNamespace) ++ name.getId
          let (environment, compositeType, environmentTerm, compositeTypeTerm) ←
            elaborateNamedRecord contractName record recordFields state
          let (leafSchema, leafTerm) ← nestedRecordSetSchema finalKey environment compositeType
            environmentTerm compositeTypeTerm state
          let parentTypes := keyTypes.dropLast
          let valueSchema := parentTypes.reverse.foldl
            (fun value keyType => LedgerValueType.map keyType value) leafSchema
          let mut valueTerm := leafTerm
          for keyType in parentTypes.reverse do
            let keyTerm ← tyTerm keyType
            valueTerm ← `(Noctium.LedgerValueType.map $keyTerm $valueTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $first:nltype => $second:nltype =>
            $third:nltype => $tail:nlmaprecordtail) => do
          let firstTy ← readTy first
          let secondTy ← readTy second
          let thirdTy ← readTy third
          let (tailTypes, asList, record, recordFields) ← readMapRecordTail tail
          let keyTypes := [firstTy, secondTy, thirdTy] ++ tailTypes
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          if fieldTypes.any (fun (_, field) => field.contractRef.isSome) then
            throwErrorAt state "typed contract reference fields are unsupported for this ledger layout"
          if !fieldTypes.isEmpty then
            recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
          let leafSchema := if asList then LedgerValueType.«list» environment compositeType
            else .composite environment compositeType
          let valueSchema := keyTypes.reverse.foldl
            (fun value keyType => LedgerValueType.map keyType value) leafSchema
          let mut valueTerm ← if asList then
            `(Noctium.LedgerValueType.«list» $environmentTerm $compositeTypeTerm)
          else
            `(Noctium.LedgerValueType.composite $environmentTerm $compositeTypeTerm)
          for keyType in keyTypes.reverse do
            let keyTerm ← tyTerm keyType
            valueTerm ← `(Noctium.LedgerValueType.map $keyTerm $valueTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $outer:nltype => $tail:nlrecordmaptail) => do
          let outerTy ← readTy outer
          let (restTypes, keyRecord, keyFields, valueDecl) ← readRecordMapTail tail
          let parentTypes ← restTypes.mapM readTy
          let parentTypes := outerTy :: parentTypes
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((keyEnvironment, keyType, keyEnvironmentTerm, keyTypeTerm), sourceKeys) ←
            elaborateTypedLedgerRecord contractName keyRecord keyFields state
          unless sourceKeys.isEmpty do
            recordKeyFieldTypes := (id.getId.toString, sourceKeys) :: recordKeyFieldTypes
          let (recordValueSchema, recordValueTerm) ← match valueDecl with
            | .scalar valueType => do
              let valueSource ← readCircuitSourceType valueType
              if let some interface := valueSource.contractRef then
                contractRefState := (id.getId.toString, interface) :: contractRefState
              if valueSource.nominalUInt.isSome then
                nominalCollections := (id.getId.toString,
                  {scalarValue := valueSource.nominalUInt}) :: nominalCollections
              let valueSchema := LedgerValueType.recordMapKey
                keyEnvironment keyType valueSource.type
              let valueTy ← tyTerm valueSource.type
              let valueTerm ← `(Noctium.LedgerValueType.recordMapKey
                $keyEnvironmentTerm $keyTypeTerm $valueTy)
              pure (valueSchema, valueTerm)
            | .composite valueRecord valueFields => do
              let ((valueEnvironment, valueType, valueEnvironmentTerm, valueTypeTerm),
                  sourceValues) ← elaborateTypedLedgerRecord contractName valueRecord valueFields state
                    _root_.Bool.false _root_.Bool.true
              unless sourceValues.isEmpty do
                recordFieldTypes := (id.getId.toString, sourceValues) :: recordFieldTypes
              match LedgerValueType.mapRecordFields valueEnvironment valueType with
              | .ok _ => pure ()
              | .error message => throwErrorAt state message
              let valueSchema := LedgerValueType.recordMapComposite
                keyEnvironment keyType valueEnvironment valueType
              let valueTerm ← `(Noctium.LedgerValueType.recordMapComposite
                $keyEnvironmentTerm $keyTypeTerm $valueEnvironmentTerm $valueTypeTerm)
              pure (valueSchema, valueTerm)
          match LedgerValueType.recordMapKeyFieldsAtDepth keyEnvironment keyType parentTypes.length with
          | .ok _ => pure ()
          | .error message =>
            if parentTypes.length > 13 then
              throwErrorAt state "{message} for '{id.getId}' (limit 13 parent keys)"
            throwErrorAt state message
          let valueSchema := parentTypes.reverse.foldl
            (fun value keyType => LedgerValueType.map keyType value) recordValueSchema
          let mut valueTerm := recordValueTerm
          for keyType in parentTypes.reverse do
            let keyTerm ← tyTerm keyType
            valueTerm ← `(Noctium.LedgerValueType.map $keyTerm $valueTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $key:nltype => Set struct $record:ident { $recordFields:nlcompositefield* }) => do
          let keyTy ← readTy key
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          if fieldTypes.any (fun (_, field) => field.contractRef.isSome) then
            throwErrorAt state "typed contract reference fields are unsupported for this ledger layout"
          if fieldTypes.any (fun (_, field) => field.nominalUInt.isSome) then
            throwErrorAt state "nominal UInt record fields are unsupported for this ledger layout"
          unless fieldTypes.isEmpty do
            recordKeyFieldTypes := (id.getId.toString, fieldTypes) :: recordKeyFieldTypes
          let (valueSchema, valueTerm) ← nestedRecordSetSchema keyTy environment compositeType
            environmentTerm compositeTypeTerm state
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| $listKind:ident $id:ident : struct $record:ident { $recordFields:nlcompositefield* }) => do
          unless listKind.getId.toString == "list" do
            throwErrorAt listKind "unsupported recursive List state declaration"
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.true _root_.Bool.true
          match LedgerValueType.listElementFields environment compositeType with
          | .ok _ => pure ()
          | .error message => throwErrorAt state message
          if !fieldTypes.isEmpty then
            recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
          let valueSchema := LedgerValueType.«list» environment compositeType
          let valueTerm ← `(Noctium.LedgerValueType.«list» $environmentTerm $compositeTypeTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $key:nltype => $listKind:ident struct $record:ident { $recordFields:nlcompositefield* }) => do
          let keyTy ← readTy key
          let contractName := (← getCurrNamespace) ++ name.getId
          if listKind.getId.toString == "List" then
            let nestedCount := nestedRecordFieldCount recordFields
            if nestedCount > 0 then
              unless keyTy == .bytes 32 do
                throwErrorAt state "nested record Lists below one owner require a Bytes32 key"
              unless nestedCount == 1 do
                throwErrorAt state "one-owner record Lists support one nested named field"
            let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
              elaborateTypedLedgerRecord contractName record recordFields state
                _root_.Bool.true _root_.Bool.true
            match LedgerValueType.listElementFields environment compositeType with
            | .ok _ => pure ()
            | .error message => throwErrorAt state message
            if !fieldTypes.isEmpty then
              recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
            let valueSchema := LedgerValueType.map keyTy (.«list» environment compositeType)
            let valueTerm ← `(Noctium.LedgerValueType.map $(← tyTerm keyTy)
              (Noctium.LedgerValueType.«list» $environmentTerm $compositeTypeTerm))
            pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
          else if listKind.getId.toString == "Set" then
            let (environment, compositeType, environmentTerm, compositeTypeTerm) ←
              elaborateNamedRecord contractName record recordFields state
            let (valueSchema, valueTerm) ← nestedRecordSetSchema keyTy environment compositeType
              environmentTerm compositeTypeTerm state
            pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
          else
            throwErrorAt listKind "unsupported recursive tree value declaration"
        | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => $listKind:ident struct $record:ident { $recordFields:nlcompositefield* }) => do
          unless listKind.getId.toString == "List" do
            throwErrorAt listKind "unsupported recursive tree value declaration"
          let outerTy ← readTy outer
          let innerTy ← readTy inner
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          match LedgerValueType.listElementFields environment compositeType with
          | .ok _ => pure ()
          | .error message => throwErrorAt state message
          if !fieldTypes.isEmpty then
            recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
          let valueSchema := LedgerValueType.map outerTy
            (.map innerTy (.«list» environment compositeType))
          let outerTerm ← tyTerm outerTy
          let innerTerm ← tyTerm innerTy
          let valueTerm ← `(Noctium.LedgerValueType.map $outerTerm
            (Noctium.LedgerValueType.map $innerTerm
              (Noctium.LedgerValueType.«list» $environmentTerm $compositeTypeTerm)))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| $listKind:ident $id:ident : $element:nltype) => do
          unless listKind.getId.toString == "list" do
            throwErrorAt listKind "expected a scalar List declaration"
          let sourceType ← readCircuitSourceType element _root_.Bool.false _root_.Bool.true
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntLists := nominalUIntLists ++ [(id.getId.toString, nominalUInt)]
          if let some interface := sourceType.contractRef then
            contractRefState := (id.getId.toString, interface) :: contractRefState
          let (kind, term) ← elaborateScalarListDecl [] sourceType.type
          pure (id, kind, term)
        | `(nlstate| tree $id:ident : $key:nltype => $listKind:ident $element:nltype) => do
          unless listKind.getId.toString == "List" do
            throwErrorAt listKind "expected a List value in the recursive tree"
          let sourceType ← readCircuitSourceType element _root_.Bool.false _root_.Bool.true
          unless sourceType.contractRef.isNone do
            throwErrorAt element "typed contract reference Lists require root storage"
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntLists := nominalUIntLists ++ [(id.getId.toString, nominalUInt)]
          let (kind, term) ← elaborateScalarListDecl [key] sourceType.type
          pure (id, kind, term)
        | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => $listKind:ident $element:nltype) => do
          unless listKind.getId.toString == "List" do
            throwErrorAt listKind "expected a List value in the recursive tree"
          let sourceType ← readCircuitSourceType element _root_.Bool.false _root_.Bool.true
          unless sourceType.contractRef.isNone do
            throwErrorAt element "typed contract reference Lists require root storage"
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntLists := nominalUIntLists ++ [(id.getId.toString, nominalUInt)]
          let (kind, term) ← elaborateScalarListDecl [outer, inner] sourceType.type
          pure (id, kind, term)
        | `(nlstate| sealed tree $id:ident : $outer:nltype => $inner:nltype => $value:nltype)
        | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => $value:nltype) => do
          let outer ← readCollectionScalarSourceType outer _root_.Bool.true
          let inner ← readCollectionScalarSourceType inner _root_.Bool.true
          let value ← readCollectionScalarSourceType value _root_.Bool.true
          let nominal : CollectionNominals := {
            pathKeys := [outer.nominalUInt, inner.nominalUInt],
            pathFieldKeys := [outer.nominalField, inner.nominalField],
            scalarValue := value.nominalUInt
            scalarFieldValue := value.nominalField}
          unless nominal.isEmpty do
            nominalCollections := (id.getId.toString, nominal) :: nominalCollections
          let outerTy := outer.type
          let innerTy := inner.type
          let valueTy := value.type
          let valueSchema := LedgerValueType.map outerTy
            (.map innerTy (.scalar valueTy))
          let outerTerm ← tyTerm outerTy
          let innerTerm ← tyTerm innerTy
          let valueTerm ← tyTerm valueTy
          pure (id, StateKind.tree valueSchema, ←
            `(Noctium.StateKind.tree
              (Noctium.LedgerValueType.map $outerTerm
                (Noctium.LedgerValueType.map $innerTerm
                  (Noctium.LedgerValueType.scalar $valueTerm)))))
        | _ => throwErrorAt state "unsupported Noctium state declaration"
      if let some line := declaredLines.lookup id.getId.toString then
        throwErrorAt id s!"State '{id.getId}' is already declared at line {line}.\nhelp: Give each state declaration a unique name and update its uses."
      schema := schema ++ [(id.getId.toString, kind)]
      declaredLines := (id.getId.toString, (fileMap.toPosition (id.raw.getPos?.getD 0)).line) :: declaredLines
      let isSealed := startsWith "sealed" state
      concreteSchema := concreteSchema ++
        [{name := id.getId.toString, kind, «sealed» := isSealed}]
      stateTerms := stateTerms.push (← stateDeclTerm id term isSealed state)
    let stateList ← stateListTerm name stateTerms
    return {
      coinState := coinState
      schema := schema
      nominalUIntCells := nominalUIntCells
      nominalFieldCells := nominalFieldCells
      nominalUIntLists := nominalUIntLists
      nominalCollections := nominalCollections
      contractRefState := contractRefState
      recordFieldTypes := recordFieldTypes
      recordKeyFieldTypes := recordKeyFieldTypes
      merkleLeafTypes := merkleLeafTypes
      concreteSchema := concreteSchema
      constructorSyntax? := constructorSyntax?
      stateList := stateList
    }

end Frontend.Core.Internal

end Noctium
