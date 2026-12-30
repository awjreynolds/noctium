import Noctium.Frontend.Core.ConstructorInputs

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

private def checkMerkleLeafWidth (source : Syntax) (fields : List Ty) : CommandElabM Unit := do
  let widths ← fields.mapM fun ty =>
    match merkleLeafWidth ty with
    | some width => pure width
    | none => throwErrorAt source "MerkleTree leaves require Native, Bool, bounded UInt, fixed Bytes, JubjubPoint or a foreign curve value"
  unless widths.sum + 6 ≤ Noctium.maxByteOperationLength do
    throwErrorAt source s!"MerkleTree leaf exceeds the maximum preimage length of {Noctium.maxByteOperationLength}"

namespace Frontend.Core.Internal

def readMerkleSpec (spec : TSyntax `nlmerklespec) : CommandElabM (Nat × MerkleLeafType) := do
  let (depth, leaf) ← match spec with
    | `(nlmerklespec| $depth:num $[of $leaf:nltype]?) => do
      let leafType ← match leaf with
        | none => pure (MerkleLeafType.scalar Ty.native)
        | some source => do
          let enumeration? ← match source with
            | `(nltype| $enumName:ident) => do
              let registry := noctiumNominalEnumTypeRegistry.getState (← getEnv)
              let current := ((← getCurrNamespace) ++ enumName.getId).toString
              pure ((registry.find? (·.1 == current) <|>
                registry.find? (·.1 == enumName.getId.toString)).map Prod.snd)
            | _ => pure none
          match enumeration? with
          | some enumeration => do
            unless enumeration.maximum < 256 do
              throwErrorAt source "MerkleTree fieldless enum leaves require a one-byte ordinal"
            checkMerkleLeafWidth spec [enumeration.valueType]
            pure (.enumeration enumeration)
          | none => do
            let ty ← readTy source
            checkMerkleLeafWidth spec [ty]
            pure (.scalar ty)
      pure (depth.getNat, leafType)
    | `(nlmerklespec| $depth:num of struct $name:ident { $fields:nlmerkleafield* }) => do
      let id := name.getId.toString
      let mut layoutFields : Array Types.Field := #[]
      let mut nestedDeclarations : Array Types.StructDecl := #[]
      let mut leafFields : Array (String × Ty) := #[]
      for field in fields do
        let (layoutField, nested, leaves) ← readMerkleCompositeField id "" field
        layoutFields := layoutFields.push layoutField
        for declaration in nested do
          nestedDeclarations := nestedDeclarations.push declaration
        for leaf in leaves do
          leafFields := leafFields.push leaf
      let flattenedFields := leafFields.toList
      checkMerkleLeafWidth spec (flattenedFields.map Prod.snd)
      let environment : Types.CompositeEnv := {
        structures := {id, fields := layoutFields.toList} :: nestedDeclarations.toList
      }
      match Types.checkedLayout Types.defaultLimits environment (.structure id) with
      | .ok _ => pure (depth.getNat, MerkleLeafType.record flattenedFields)
      | .error diagnostic => throwErrorAt spec diagnostic.message
    | _ => throwErrorAt spec "expected a MerkleTree depth and optional leaf type"
  unless 2 ≤ depth && depth ≤ 32 do
    throwErrorAt spec "MerkleTree depth must be between 2 and 32"
  pure (depth, leaf)

def merkleDeclaration? (state : TSyntax `nlstate) :
    Option (TSyntax `ident × List (TSyntax `nltype) × TSyntax `nlmerklespec × _root_.Bool) :=
  match state with
  | `(nlstate| merkleTree $id:ident : $spec:nlmerklespec) => some (id, [], spec, Bool.false)
  | `(nlstate| historicMerkleTree $id:ident : $spec:nlmerklespec) => some (id, [], spec, Bool.true)
  | `(nlstate| tree $id:ident : $key:nltype => MerkleTree $spec:nlmerklespec) =>
    some (id, [key], spec, Bool.false)
  | `(nlstate| tree $id:ident : $key:nltype => HistoricMerkleTree $spec:nlmerklespec) =>
    some (id, [key], spec, Bool.true)
  | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => MerkleTree $spec:nlmerklespec) =>
    some (id, [outer, inner], spec, Bool.false)
  | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => HistoricMerkleTree $spec:nlmerklespec) =>
    some (id, [outer, inner], spec, Bool.true)
  | _ => none

def elaborateMerkleState (keys : List (TSyntax `nltype)) (depth : Nat)
    (historic : _root_.Bool) : CommandElabM (StateKind × TSyntax `term) := do
  if keys.isEmpty then
    if historic then
      return (.historicMerkleTree depth, ← `(Noctium.StateKind.historicMerkleTree $(natTerm depth)))
    return (.merkleTree depth, ← `(Noctium.StateKind.merkleTree $(natTerm depth)))
  let historyTerm ← if historic then `(Bool.true) else `(Bool.false)
  let mut schema := LedgerValueType.merkleTree depth historic
  let mut term ← `(Noctium.LedgerValueType.merkleTree $(natTerm depth) $historyTerm)
  for key in keys.reverse do
    let keyTy ← readTy key
    schema := .map keyTy schema
    term ← `(Noctium.LedgerValueType.map $(← tyTerm keyTy) $term)
  pure (.tree schema, ← `(Noctium.StateKind.tree $term))

end Frontend.Core.Internal

private def coinRecordFields : CommandElabM (TSyntaxArray `nlcompositefield) := do
  let nonce := mkIdent `nonce
  let color := mkIdent `color
  let value := mkIdent `value
  pure #[← `(nlcompositefield| $nonce:ident : Bytes32), ← `(nlcompositefield| $color:ident : Bytes32),
    ← `(nlcompositefield| $value:ident : UInt 128)]

private partial def expandCoinRecordTail (fields : TSyntaxArray `nlcompositefield) :
    TSyntax `nlmaprecordtail → CommandElabM (Option (TSyntax `nlmaprecordtail))
  | `(nlmaprecordtail| $coin:ident) => do
    unless coin.getId == `Coin do
      throwErrorAt coin "expected 'Coin' or 'struct {coin.getId} \{ ... }' as the Map value"
    some <$> `(nlmaprecordtail| struct $coin:ident { $fields* })
  | `(nlmaprecordtail| $kind:ident $coin:ident) => do
    unless coin.getId == `Coin do throwErrorAt coin "expected 'Coin' as the collection element"
    some <$> `(nlmaprecordtail| $kind:ident struct $coin:ident { $fields* })
  | `(nlmaprecordtail| $key:nltype => $tail:nlmaprecordtail) => do
    (← expandCoinRecordTail fields tail).mapM fun tail =>
      `(nlmaprecordtail| $key:nltype => $tail:nlmaprecordtail)
  | _ => pure none

private partial def expandCoinSetTail (fields : TSyntaxArray `nlcompositefield) :
    TSyntax `nlmapsettail → CommandElabM (Option (TSyntax `nlmapsettail))
  | `(nlmapsettail| Set $coin:ident) => do
    unless coin.getId == `Coin do throwErrorAt coin "expected 'Coin' as the Set element"
    some <$> `(nlmapsettail| Set struct $coin:ident { $fields* })
  | `(nlmapsettail| $key:nltype => $tail:nlmapsettail) => do
    (← expandCoinSetTail fields tail).mapM fun tail =>
      `(nlmapsettail| $key:nltype => $tail:nlmapsettail)
  | _ => pure none

private partial def expandCoinKeyTail (fields : TSyntaxArray `nlcompositefield) :
    TSyntax `nlrecordmaptail → CommandElabM (Option (TSyntax `nlrecordmaptail))
  | `(nlrecordmaptail| struct $record:ident { $keys:nlcompositefield* } => $value:nltype) => do
    if isNamedType `Coin value then
      let coin := mkIdentFrom value `Coin
      some <$> `(nlrecordmaptail| struct $record:ident { $keys* } => struct $coin:ident { $fields* })
    else pure none
  | `(nlrecordmaptail| $key:nltype => $tail:nlrecordmaptail) => do
    (← expandCoinKeyTail fields tail).mapM fun tail =>
      `(nlrecordmaptail| $key:nltype => $tail:nlrecordmaptail)
  | _ => pure none

private def ledgerAggregateFields (source : TSyntax `nltype)
    (parentName : String := "") (fuel : Nat := Types.defaultLimits.maxExpandedNodes) :
    CommandElabM (Array (Ident × TSyntax `nltype)) := do
  let remaining + 1 := fuel | throwErrorAt source "ledger aggregate exceeds the node limit"
  let indexed := fun (items : Array (TSyntax `nltype)) =>
    items.zipIdx.map fun (item, i) => (s!"item{i}", item)
  let children ← match source with
    | `(nltype| Vector($length:num, $element:nltype)) => do
      unless 0 < length.getNat && length.getNat ≤ Types.defaultLimits.maxExpandedLeaves do
        throwErrorAt length s!"ledger vector length must be between 1 and {Types.defaultLimits.maxExpandedLeaves}"
      pure (indexed (Array.replicate length.getNat element))
    | `(nltype| [$items:nltype,*]) => do
      if items.getElems.isEmpty then throwErrorAt source "ledger tuples require at least one element"
      pure (indexed items.getElems)
    | `(nltype| Maybe($item:nltype)) => pure #[("is_some", ← `(nltype| Bool)), ("value", item)]
    | `(nltype| Either($a:nltype, $b:nltype)) =>
      pure #[("is_left", ← `(nltype| Bool)), ("left", a), ("right", b)]
    | _ => return if parentName.isEmpty then #[] else #[(mkIdentFrom source (.mkSimple parentName), source)]
  let mut fields := #[]
  for (label, ty) in children do
    let path := if parentName.isEmpty then label else parentName ++ "_" ++ label
    fields := fields ++ (← ledgerAggregateFields ty path remaining)
    if fields.size > Types.defaultLimits.maxExpandedLeaves then
      throwErrorAt source "ledger aggregate exceeds the field limit"
  return fields
termination_by structural fuel

namespace Frontend.Core.Internal

def expandLedgerAggregate (state : TSyntax `nlstate) : CommandElabM (TSyntax `nlstate) := do
  let record := fun (id : Ident) (suffix : String) =>
    mkIdentFrom id (.mkSimple (id.getId.toString ++ suffix))
  let fields := fun (source : TSyntax `nltype) => do
    (← ledgerAggregateFields source).mapM fun (label, ty) =>
      `(nlcompositefield| $label:ident : $ty:nltype)
  let leaf := fun (id : Ident) (depth : TSyntax `num) (source : TSyntax `nltype) => do
    let items ← (← ledgerAggregateFields source).mapM fun (label, ty) =>
      `(nlmerkleafield| $label:ident : $ty:nltype)
    if items.isEmpty then return none
    return some (← `(nlmerklespec| $depth:num of struct $(record id "Leaf"):ident { $items* }))
  match state with
  | `(nlstate| cell $id:ident : $ty:nltype) =>
    let fs ← fields ty
    if fs.isEmpty then return state
    `(nlstate| cell $id:ident : struct $(record id "Value"):ident { $fs* })
  | `(nlstate| sealed cell $id:ident : $ty:nltype) =>
    let fs ← fields ty
    if fs.isEmpty then return state
    `(nlstate| sealed cell $id:ident : struct $(record id "Value"):ident { $fs* })
  | `(nlstate| set $_:ident : Vector($_:num, Native)) => return state
  | `(nlstate| set $id:ident : $ty:nltype) =>
    let fs ← fields ty
    if fs.isEmpty then return state
    `(nlstate| set $id:ident : struct $(record id "Key"):ident { $fs* })
  | `(nlstate| map $id:ident : $k:nltype => $v:nltype) =>
    let vs ← fields v
    if let `(nltype| Vector($_:num, Native)) := k then
      if vs.isEmpty then return state
      return ← `(nlstate| map $id:ident : $k:nltype => struct $(record id "Value"):ident { $vs* })
    let ks ← fields k
    let key := record id "Key"
    let value := record id "Value"
    if ks.isEmpty && vs.isEmpty then return state
    if ks.isEmpty then return ← `(nlstate| tree $id:ident : $k:nltype => struct $value:ident { $vs* })
    if vs.isEmpty then return ← `(nlstate| tree $id:ident : struct $key:ident { $ks* } => $v:nltype)
    `(nlstate| tree $id:ident : struct $key:ident { $ks* } => struct $value:ident { $vs* })
  | `(nlstate| merkleTree $id:ident : $depth:num of $ty:nltype) =>
    let some spec ← leaf id depth ty | return state
    `(nlstate| merkleTree $id:ident : $spec:nlmerklespec)
  | `(nlstate| historicMerkleTree $id:ident : $depth:num of $ty:nltype) =>
    let some spec ← leaf id depth ty | return state
    `(nlstate| historicMerkleTree $id:ident : $spec:nlmerklespec)
  | _ => return state

def expandCoinState (state : TSyntax `nlstate) :
    CommandElabM (TSyntax `nlstate × Option String) := do
  let fields ← coinRecordFields
  let coin := mkIdent `Coin
  let isCoin := isNamedType `Coin
  let expanded : Option (TSyntax `ident × TSyntax `nlstate) ← match state with
    | `(nlstate| cell $id:ident : $value:nltype) =>
      if isCoin value then pure (some (id, ← `(nlstate| cell $id:ident : struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| set $id:ident : $value:nltype) =>
      if isCoin value then pure (some (id, ← `(nlstate| set $id:ident : struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| $kind:ident $id:ident : $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| $kind:ident $id:ident : struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $key:nltype => $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $key:nltype => struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $key:nltype => $kind:ident $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $key:nltype => $kind:ident struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $key:nltype => Set $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $key:nltype => Set struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $a:nltype => $b:nltype => struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $kind:ident $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $kind:ident struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $a:nltype => $b:nltype => Set $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $a:nltype => $b:nltype => Set struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $c:nltype => $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $c:nltype =>
          struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $c:nltype => $tail:nlmaprecordtail) => do
      (← expandCoinRecordTail fields tail).mapM fun tail => do
        pure (id, ← `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $c:nltype => $tail:nlmaprecordtail))
    | `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $tail:nlmapsettail) => do
      (← expandCoinSetTail fields tail).mapM fun tail => do
        pure (id, ← `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $tail:nlmapsettail))
    | `(nlstate| tree $id:ident : struct $record:ident { $keys:nlcompositefield* } => $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : struct $record:ident { $keys* } =>
          struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $key:nltype => $tail:nlrecordmaptail) => do
      (← expandCoinKeyTail fields tail).mapM fun tail => do
        pure (id, ← `(nlstate| tree $id:ident : $key:nltype => $tail:nlrecordmaptail))
    | _ => pure none
  match expanded with
  | some (id, expandedState) =>
    pure (⟨expandedState.raw.setInfo state.raw.getHeadInfo⟩, some id.getId.toString)
  | none => pure (state, none)

def nestedRecordSetSchema (keyTy : Ty)
    (environment : Types.CompositeEnv) (recordType : Types.CompositeType)
    (environmentTerm recordTypeTerm : TSyntax `term) (source : TSyntax `nlstate) :
    CommandElabM (LedgerValueType × TSyntax `term) := do
  match LedgerValueType.recordSetKeyFields environment recordType with
  | .error message => throwErrorAt source message
  | .ok _ => pure ()
  let keyTerm ← tyTerm keyTy
  let schema := LedgerValueType.map keyTy (.recordSet environment recordType)
  let term ← `(Noctium.LedgerValueType.map $keyTerm
    (Noctium.LedgerValueType.recordSet $environmentTerm $recordTypeTerm))
  pure (schema, term)

partial def readMapRecordTail (tail : TSyntax `nlmaprecordtail) :
    CommandElabM (List Ty × _root_.Bool × TSyntax `ident × Array (TSyntax `nlcompositefield)) := do
  match tail with
  | `(nlmaprecordtail| struct $record:ident { $recordFields:nlcompositefield* }) =>
    pure ([], _root_.Bool.false, record, recordFields)
  | `(nlmaprecordtail| $kind:ident struct $record:ident { $recordFields:nlcompositefield* }) => do
    unless kind.getId.toString == "List" do
      throwErrorAt kind "unsupported recursive tree value declaration"
    pure ([], _root_.Bool.true, record, recordFields)
  | `(nlmaprecordtail| $key:nltype => $rest:nlmaprecordtail) => do
    let keyTy ← readTy key
    let (restTypes, asList, record, recordFields) ← readMapRecordTail rest
    pure (keyTy :: restTypes, asList, record, recordFields)
  | _ => throwErrorAt tail "expected a nested Map key or record leaf"

inductive RecordMapTailValue where
  | scalar (source : TSyntax `nltype)
  | composite (record : TSyntax `ident) (fields : Array (TSyntax `nlcompositefield))

partial def readRecordMapTail (tail : TSyntax `nlrecordmaptail) :
    CommandElabM (List (TSyntax `nltype) × TSyntax `ident ×
      Array (TSyntax `nlcompositefield) × RecordMapTailValue) := do
  match tail with
  | `(nlrecordmaptail| struct $record:ident { $recordFields:nlcompositefield* }
      => $valueType:nltype) =>
    pure ([], record, recordFields, .scalar valueType)
  | `(nlrecordmaptail| struct $keyRecord:ident { $keyFields:nlcompositefield* }
      => struct $valueRecord:ident { $valueFields:nlcompositefield* }) =>
    pure ([], keyRecord, keyFields, .composite valueRecord valueFields)
  | `(nlrecordmaptail| $key:nltype => $rest:nlrecordmaptail) => do
    let (parentTypes, record, recordFields, value) ← readRecordMapTail rest
    pure (key :: parentTypes, record, recordFields, value)
  | _ => throwErrorAt tail "expected a nested Map key followed by a record key and value"

def readCollectionScalarSourceType (source : TSyntax `nltype)
    (allowNominalField : _root_.Bool := _root_.Bool.false) : CommandElabM CircuitSourceType := do
  let sourceType ← readCircuitSourceType source allowNominalField _root_.Bool.true
  unless sourceType.contractRef.isNone do
    throwErrorAt source "typed contract references are not supported in scalar Maps or Sets"
  pure sourceType

partial def readMapSetTail (tail : TSyntax `nlmapsettail) :
    CommandElabM (List Ty × TSyntax `ident × Array (TSyntax `nlcompositefield)) := do
  match tail with
  | `(nlmapsettail| Set struct $record:ident { $recordFields:nlcompositefield* }) =>
    pure ([], record, recordFields)
  | `(nlmapsettail| $key:nltype => $rest:nlmapsettail) => do
    let keyTy ← readTy key
    let (restTypes, record, recordFields) ← readMapSetTail rest
    pure (keyTy :: restTypes, record, recordFields)
  | _ => throwErrorAt tail "expected a nested Map key or record Set leaf"

def checkedRootNativeVectorKeyLayout (length : Nat) (source : TSyntax `nlstate)
    (label : String) :
    CommandElabM (Types.CompositeEnv × Types.CompositeType × TSyntax `term × TSyntax `term) := do
  unless 0 < length && length ≤ Types.defaultLimits.maxVectorLength do
    throwErrorAt source
      s!"root {label} length must be between 1 and {Types.defaultLimits.maxVectorLength}"
  let environment : Types.CompositeEnv := {}
  let compositeType : Types.CompositeType := .vector length (.scalar .native)
  let environmentTerm ← `(({} : Noctium.Types.CompositeEnv))
  let nativeType ← tyTerm .native
  let compositeTypeTerm ← `(Noctium.Types.CompositeType.vector $(natTerm length)
    (Noctium.Types.CompositeType.scalar $nativeType))
  match LedgerValueType.ledgerRecordFields environment compositeType with
  | .error message => throwErrorAt source message
  | .ok fields =>
    unless fields.length == length && fields.all (fun field => field.2 == .native) do
      throwErrorAt source s!"root {label} layout does not match its Native width"
  pure (environment, compositeType, environmentTerm, compositeTypeTerm)

end Frontend.Core.Internal

private def importedModuleTypeInfo? (source : TSyntax `nltype) : CommandElabM
    (Option (Name × Modules.TypeInfo)) := do
  let `(nltype| $alias:ident) := source | return none
  let name := alias.getId.eraseMacroScopes
  let current := (← getCurrNamespace) ++ name
  let registry := noctiumImportedModuleTypeRegistry.getState (← getEnv)
  if let some (_, info) := registry.find? (·.1 == current.toString) then
    return some (current, info)
  return (registry.find? (·.1 == name.toString)).map fun (_, info) => (name, info)

namespace Frontend.Core.Internal

def importedRecordSetSchema? (source : TSyntax `nltype) : CommandElabM
    (Option (LedgerValueType × TSyntax `term × List (String × CircuitSourceType))) := do
  let some (alias, info) ← importedModuleTypeInfo? source | return none
  let .structure _ := info.value | return none
  let fields ← match LedgerValueType.recordSetKeyFields info.environment info.value with
    | .ok fields => pure fields
    | .error message => throwErrorAt source message
  let sourceFields := fields.map fun (fieldName, fieldType) =>
    let nominalField := (info.nominalFieldPaths.lookup [fieldName]).map fun identity =>
      {name := identity}
    (fieldName, {type := fieldType, nominalField})
  let typeInfo := mkIdent alias
  let environmentTerm ← `(($typeInfo).environment)
  let typeTerm ← `(($typeInfo).value)
  let valueSchema := LedgerValueType.recordSet info.environment info.value
  let valueTerm ← `(Noctium.LedgerValueType.recordSet $environmentTerm $typeTerm)
  return some (valueSchema, valueTerm, sourceFields)

end Frontend.Core.Internal

end Noctium
