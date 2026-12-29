import Noctium.Frontend.Core.Expressions

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

namespace Frontend.Core.Internal

def checkedLedgerFieldValues (env : Bindings) (payload : TSyntax `nlleaves)
    (fields : List (String × Ty)) (fieldTypes : List (String × CircuitSourceType) := [])
    (nominals : CircuitNominalEnv := []) (contractRefs : List (String × Name) := [])
    (nominalFields : List (String × Option NominalFieldType) := []) :
    CommandElabM (List (Ty × TSyntax `term)) := do
  let `(nlleaves| fields($items:nlexpr,*)) := payload
    | throwErrorAt payload "ledger record payload expects fields(...)"
  let items := items.getElems.toList
  unless items.length == fields.length do
    throwErrorAt payload "ledger record field count does not match its checked layout"
  (items.zip fields).mapM fun (item, field, ty) => do
    let sourceType := (fieldTypes.lookup field).getD {type := ty}
    let value ← checkedSourceValue env nominals contractRefs item sourceType nominalFields
    pure (ty, value)

partial def lowerTreePath (env : Bindings) (schema : LedgerValueType)
    (keys : List (TSyntax `nlexpr)) (nominals : CircuitNominalEnv := [])
    (keyNominals : List (Option NominalUIntType) := [])
    (keyFieldNominals : List (Option NominalFieldType) := [])
    (fieldBindings : List (String × Option NominalFieldType) := []) :
    CommandElabM (List (TSyntax `term) × LedgerValueType) := do
  match schema, keys with
  | value, [] => pure ([], value)
  | .scalar _, _ :: _ => throwError "nested map path continues through a scalar value"
  | .set _, _ :: _ => throwError "set members have no readable value"
  | .recordSet .., _ :: _ => throwError "record Set members have no readable value"
  | .recordMapKey .., _ :: _ => throwError "record Map values are scalar and have no nested path"
  | .recordMapComposite .., _ :: _ => throwError "record Map values are composite and have no nested path"
  | .numberedSet _, _ :: _ => throwError "expected a NumberedSet operation"
  | .counter, _ :: _ => throwError "nested map path continues through a Counter value"
  | .composite .., _ :: _ => throwError "nested map path continues through a composite value"
  | .«list» .., _ :: _ => throwError "nested map path continues through a list value"
  | .merkleTree .., _ :: _ => throwError "nested map path continues through a MerkleTree value"
  | .map keyTy child, key :: rest => do
    let target : CircuitSourceType := {
      type := keyTy
      nominalUInt := keyNominals.head?.join
      nominalField := keyFieldNominals.head?.join
    }
    let scope := {bindings := env, nominalUInts := nominals, nominalFields := fieldBindings}
    let lowered := (← checkedIn scope key target).term
    let (tail, result) ← lowerTreePath env child rest nominals (keyNominals.drop 1)
      (keyFieldNominals.drop 1) fieldBindings
    pure ((← `(Noctium.PathKey.mk $(← tyTerm keyTy) $lowered)) :: tail, result)

def pathKeysTerm (keys : List (TSyntax `term)) : CommandElabM (TSyntax `term) := do
  let list ← pathKeyListTerm keys
  `(($list : List Noctium.PathKey))

def lowerCollectionEntryPath (env : Bindings) (schema : LedgerValueType)
    (keys : List (TSyntax `nlexpr)) (nominals : CircuitNominalEnv := [])
    (keyNominals : List (Option NominalUIntType) := [])
    (keyFieldNominals : List (Option NominalFieldType) := [])
    (fieldBindings : List (String × Option NominalFieldType) := []) :
    CommandElabM (TSyntax `term × LedgerValueType) := do
  let some finalKey := keys.getLast? | throwError "map or set operation requires a key"
  let index := keys.length - 1
  let (parents, parent) ← lowerTreePath env schema (keys.take index) nominals keyNominals
    keyFieldNominals fieldBindings
  let some keyTy := parent.collectionKey?
    | throwErrorAt finalKey "entry path must select a map or set"
  let target : CircuitSourceType := {
    type := keyTy
    nominalUInt := (keyNominals[index]?).join
    nominalField := (keyFieldNominals[index]?).join
  }
  let scope := {bindings := env, nominalUInts := nominals, nominalFields := fieldBindings}
  let value := (← checkedIn scope finalKey target).term
  let key ← `(Noctium.PathKey.mk $(← tyTerm keyTy) $value)
  pure (← pathKeysTerm (parents ++ [key]), parent)

partial def sourcePathParts (path : TSyntax `nlpath) :
    CommandElabM (TSyntax `ident × List (TSyntax `nlexpr)) := do
  match path with
  | `(nlpath| $storage:ident) => pure (storage, [])
  | `(nlpath| $parent:nlpath[$key:nlexpr]) => do
    let (storage, keys) ← sourcePathParts parent
    pure (storage, keys ++ [key])
  | _ => throwErrorAt path "invalid recursive state path"

end Frontend.Core.Internal

private partial def recordMapKeySteps (steps : TSyntax `nlrecordmapkeysteps) :
    CommandElabM (List (TSyntax `nlexpr) × TSyntax `nlleaves) := do
  match steps with
  | `(nlrecordmapkeysteps| [$key:nlleaves]) => pure ([], key)
  | `(nlrecordmapkeysteps| [$parent:nlexpr] $rest:nlrecordmapkeysteps) => do
    let (parents, key) ← recordMapKeySteps rest
    pure (parent :: parents, key)
  | _ => throwErrorAt steps "invalid record-key Map path"

namespace Frontend.Core.Internal

def recordMapPathParts (path : TSyntax `nlrecordmapkeypath) :
    CommandElabM (TSyntax `ident × List (TSyntax `nlexpr) × TSyntax `nlleaves) := do
  match path with
  | `(nlrecordmapkeypath| $storage:ident [$first:nlexpr] [$second:nlexpr] $steps:nlrecordmapkeysteps) =>
    let (parents, key) ← recordMapKeySteps steps
    pure (storage, first :: second :: parents, key)
  | _ => throwErrorAt path "invalid record-key Map path"

def lowerMerkleTreePath (schema : List (String × StateKind)) (env : Bindings)
    (path : TSyntax `nlpath) :
    CommandElabM (TSyntax `ident × TSyntax `term × Nat × _root_.Bool × _root_.Bool) := do
  let (storage, sourceKeys) ← sourcePathParts path
  match schema.lookup storage.getId.toString with
  | some (.merkleTree depth) => do
    unless sourceKeys.isEmpty do
      throwErrorAt path "root MerkleTree operations do not accept a key path"
    unless 2 ≤ depth && depth ≤ 32 do
      throwErrorAt path "MerkleTree depth must be between 2 and 32"
    pure (storage, ← pathKeysTerm [], depth, Bool.false, Bool.false)
  | some (.historicMerkleTree depth) => do
    unless sourceKeys.isEmpty do
      throwErrorAt path "root HistoricMerkleTree operations do not accept a key path"
    unless 2 ≤ depth && depth ≤ 32 do
      throwErrorAt path "MerkleTree depth must be between 2 and 32"
    pure (storage, ← pathKeysTerm [], depth, Bool.true, Bool.false)
  | some (.tree treeSchema) => do
    unless 1 ≤ sourceKeys.length && sourceKeys.length ≤ 12 do
      throwErrorAt path "nested MerkleTree paths require one to twelve map keys"
    let (keys, selected) ← lowerTreePath env treeSchema sourceKeys
    let .merkleTree depth historic := selected
      | throwErrorAt path "nested path does not select a MerkleTree"
    unless 2 ≤ depth && depth ≤ 32 do
      throwErrorAt path "MerkleTree depth must be between 2 and 32"
    pure (storage, ← pathKeysTerm keys, depth, historic, Bool.true)
  | _ => throwErrorAt storage "MerkleTree operation requires a MerkleTree leaf or state"

def treeStateSchema (schema : List (String × StateKind)) (storage : TSyntax `ident) :
    CommandElabM LedgerValueType := do
  match schema.lookup storage.getId.toString with
  | some (.tree value) => pure value
  | _ => throwErrorAt storage "nested path requires a declared recursive tree state"

def statePathSchema (schema : List (String × StateKind)) (storage : TSyntax `ident) :
    CommandElabM LedgerValueType := do
  let some value := (schema.lookup storage.getId.toString).bind StateKind.pathSchema
    | throwErrorAt storage "state path requires a declared map or recursive tree"
  pure value

def numberedComponent (index : Nat) : CommandElabM (TSyntax `term) :=
  `(Noctium.PathKey.mk (Noctium.Ty.uint 255) (Noctium.Expr.uint 255 $(natTerm index)))

end Frontend.Core.Internal

end Noctium
