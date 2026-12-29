import Noctium.Frontend.Core.Operations

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

namespace Frontend.Core.Internal

partial def readMerkleCompositeField (rootId path : String)
    (field : TSyntax `nlmerkleafield) :
    CommandElabM (Types.Field × List Types.StructDecl × List (String × Ty)) := do
  match field with
  | `(nlmerkleafield| $fieldName:ident : $fieldType:nltype) => do
    let name := fieldName.getId.toString
    let ty ← readTy fieldType
    let compositeType := match ty with
      | .bytes length => Types.CompositeType.bytes length
      | _ => Types.CompositeType.scalar ty
    let leafName := if path.isEmpty then name else path ++ "." ++ name
    pure ({name, type := compositeType}, [], [(leafName, ty)])
  | `(nlmerkleafield| $fieldName:ident : struct $recordName:ident { $fields:nlmerkleafield* }) => do
    let name := fieldName.getId.toString
    let fieldPath := if path.isEmpty then name else path ++ "." ++ name
    let nestedId := rootId ++ "." ++ fieldPath ++ "." ++ recordName.getId.toString
    let mut nestedFields : Array Types.Field := #[]
    let mut nestedDeclarations : Array Types.StructDecl := #[]
    let mut leafFields : Array (String × Ty) := #[]
    for nestedField in fields do
      let (layoutField, declarations, leaves) ←
        readMerkleCompositeField rootId fieldPath nestedField
      nestedFields := nestedFields.push layoutField
      for declaration in declarations do
        nestedDeclarations := nestedDeclarations.push declaration
      for leaf in leaves do
        leafFields := leafFields.push leaf
    let declaration : Types.StructDecl := {
      id := nestedId
      fields := nestedFields.toList
    }
    let parent : Types.Field := {name, type := .structure nestedId}
    pure (parent, declaration :: nestedDeclarations.toList, leafFields.toList)
  | _ => throwErrorAt field "expected a scalar or nested struct MerkleTree field"

end Frontend.Core.Internal

private partial def elaborateTypedLedgerFields (parentId pathPrefix : String)
    (recordFields : Array (TSyntax `nlcompositefield)) (owner : Syntax)
    (allowNominalField : _root_.Bool := _root_.Bool.false) :
    CommandElabM (Array (TSyntax `term) × List Types.Field × Array (TSyntax `term) ×
      List Types.StructDecl × List (String × CircuitSourceType)) := do
  let mut fieldTerms : Array (TSyntax `term) := #[]
  let mut fieldValues : List Types.Field := []
  let mut nestedTerms : Array (TSyntax `term) := #[]
  let mut nestedValues : List Types.StructDecl := []
  let mut fieldTypes : List (String × CircuitSourceType) := []
  for field in recordFields do
    match field with
    | `(nlcompositefield| $fieldName:ident : $fieldType:nltype) => do
      let name := fieldName.getId.toString
      let sourceType ← readCircuitSourceType fieldType (allowNominalField && pathPrefix.isEmpty) _root_.Bool.true
      let fieldTy := sourceType.type
      let physicalName := if pathPrefix.isEmpty then name else s!"{pathPrefix}_{name}"
      if sourceType.contractRef.isSome || sourceType.nominalUInt.isSome ||
          sourceType.nominalField.isSome then
        fieldTypes := fieldTypes ++ [(physicalName, sourceType)]
      fieldValues := fieldValues ++ [{name, type := .scalar fieldTy}]
      let fieldTypeTerm ← `(Noctium.Types.CompositeType.scalar $(← tyTerm fieldTy))
      let fieldSpan ← spanTerm field
      fieldTerms := fieldTerms.push (← `({ name := $(stringTerm name), type := $fieldTypeTerm, span := $fieldSpan : Noctium.Types.Field }))
    | `(nlcompositefield| $fieldName:ident : struct $record:ident { $children:nlcompositefield* }) => do
      let name := fieldName.getId.toString
      let path := if pathPrefix.isEmpty then name else s!"{pathPrefix}_{name}"
      let nestedId := s!"{parentId}.{path}.{record.getId}"
      let (childTerms, childFields, descendantTerms, descendants, childTypes) ←
        elaborateTypedLedgerFields nestedId path children owner allowNominalField
      let structSpan ← spanTerm field
      let nestedTerm ← `({ id := $(stringTerm nestedId), fields := [$childTerms,*], span := $structSpan : Noctium.Types.StructDecl })
      let structureFieldType ← `(Noctium.Types.CompositeType.structure $(stringTerm nestedId))
      let fieldSpan ← spanTerm field
      fieldTerms := fieldTerms.push (← `({ name := $(stringTerm name), type := $structureFieldType, span := $fieldSpan : Noctium.Types.Field }))
      fieldValues := fieldValues ++ [{name, type := .structure nestedId}]
      nestedTerms := nestedTerms ++ descendantTerms
      nestedTerms := nestedTerms.push nestedTerm
      nestedValues := nestedValues ++ descendants ++ [{id := nestedId, fields := childFields}]
      fieldTypes := fieldTypes ++ childTypes
    | _ => throwErrorAt field "expected a scalar or nested named ledger record field"
  pure (fieldTerms, fieldValues, nestedTerms, nestedValues, fieldTypes)

namespace Frontend.Core.Internal

def nestedRecordFieldCount (recordFields : Array (TSyntax `nlcompositefield)) : Nat :=
  recordFields.foldl (fun count field =>
    match field with
    | `(nlcompositefield| $_:ident : struct $_:ident { $_:nlcompositefield* }) => count + 1
    | _ => count) 0

def elaborateTypedLedgerRecord (contractName : Name) (record : TSyntax `ident)
    (recordFields : Array (TSyntax `nlcompositefield)) (owner : Syntax)
    (allowNested : _root_.Bool := _root_.Bool.false)
    (allowNominalField : _root_.Bool := _root_.Bool.false) :
    CommandElabM ((Types.CompositeEnv × Types.CompositeType × TSyntax `term × TSyntax `term) ×
      List (String × CircuitSourceType)) := do
  if !allowNested && nestedRecordFieldCount recordFields > 0 then
    throwErrorAt owner "nested named records require a root List or one-owner Bytes32 List"
  let typeId := contractName.toString ++ "." ++ record.getId.toString
  let (fieldTerms, fieldValues, nestedTerms, nestedValues, fieldTypes) ←
    elaborateTypedLedgerFields typeId "" recordFields owner allowNominalField
  let structSpan ← spanTerm owner
  let structureTerm ← `({ id := $(stringTerm typeId), fields := [$fieldTerms,*], span := $structSpan : Noctium.Types.StructDecl })
  let allTerms := #[structureTerm] ++ nestedTerms
  let environmentTerm ← `({ structures := [$allTerms,*] : Noctium.Types.CompositeEnv })
  let compositeType := Types.CompositeType.structure typeId
  let compositeTypeTerm ← `(Noctium.Types.CompositeType.structure $(stringTerm typeId))
  let environment : Types.CompositeEnv := {
    structures := [{id := typeId, fields := fieldValues}] ++ nestedValues
  }
  pure ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes)

def elaborateNamedRecord (contractName : Name) (record : TSyntax `ident)
    (recordFields : Array (TSyntax `nlcompositefield)) (owner : Syntax) :
    CommandElabM (Types.CompositeEnv × Types.CompositeType × TSyntax `term × TSyntax `term) := do
  let (layout, fieldTypes) ← elaborateTypedLedgerRecord contractName record recordFields owner
  if fieldTypes.any (fun (_, field) => field.contractRef.isSome) then
    throwErrorAt owner "typed contract reference fields are unsupported for this ledger layout"
  if fieldTypes.any (fun (_, field) => field.nominalField.isSome) then
    throwErrorAt owner "nominal Field record fields are unsupported for this ledger layout"
  unless fieldTypes.isEmpty do
    throwErrorAt owner "nominal UInt record fields are unsupported for this ledger layout"
  pure layout

end Frontend.Core.Internal

end Noctium
