import Noctium.Frontend.Core.Paths
import Noctium.Frontend.Core.Circuits

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

namespace Frontend.Core.Internal

def CircuitInfo.readableInputs (info : CircuitInfo) : List (String × Ty) :=
  let offered := info.offeredCoins.flatMap offeredCoinInputs
  info.inputs.filter fun input => !offered.contains input

def addReferences (env : Bindings) (items : List (String × Ty)) : CommandElabM Bindings := do
  let mut env := env
  for (name, ty) in items do
    if env.any (fun p => p.1 == name) then throwError "ambiguous circuit input/output '{name}'"
    env := (name, ty, ← `(@Noctium.Expr.ref $(← tyTerm ty) $(stringTerm name))) :: env
  pure env

end Frontend.Core.Internal

/-- Check and quote a source expression against an explicit typed alias
environment. Authoring uses this to retain logical expressions across aggregate
output expansion without adding physical circuit outputs. -/
def quoteSourceExpression (env : List (String × Ty × TSyntax `term))
    (stx : TSyntax `nlexpr) (ty : Ty) : CommandElabM (TSyntax `term) :=
  checkedExpression env stx ty

namespace Frontend.Core.Internal

def addLogicalReferences (env : Bindings)
    (items : List (String × Ty × Name)) : CommandElabM Bindings := do
  let mut env := env
  for (name, ty, declaration) in items do
    if env.any (fun p => p.1 == name) then
      throwError "ambiguous logical output alias '{name}'"
    let value : TSyntax `term := ⟨mkIdent declaration⟩
    env := (name, ty, value) :: env
  pure env

def addReferenceAs (env : Bindings) (sourceName internalName : String) (ty : Ty) :
    CommandElabM Bindings := do
  pure ((sourceName, ty, ← `(@Noctium.Expr.ref $(← tyTerm ty) $(stringTerm internalName))) :: env)

inductive MerkleLeafType where
  | scalar (ty : Ty)
  | record (fields : List (String × Ty))
  | enumeration (type : NominalEnumType)

end Frontend.Core.Internal

deriving instance BEq for MerkleLeafType

namespace Frontend.Core.Internal

structure OptionalRecordHead where
  presentName : String
  recordName : String
  environment : Types.CompositeEnv
  type : Types.CompositeType
  fields : List (String × Ty)
  fieldPaths : List (List String × String × Ty) := []
  nominalUIntFields : List (String × NominalUIntType) := []

structure CollectionNominals where
  /-- Nominal identities for each Map key, followed by the member key for a leaf Set. -/
  pathKeys : List (Option NominalUIntType) := []
  /-- Nominal Field identities for the same keys, currently used by root scalar Sets. -/
  pathFieldKeys : List (Option NominalFieldType) := []
  scalarValue : Option NominalUIntType := none
  scalarFieldValue : Option NominalFieldType := none

def CollectionNominals.isEmpty (nominals : CollectionNominals) : _root_.Bool :=
  nominals.scalarValue.isNone && nominals.scalarFieldValue.isNone && nominals.pathKeys.all Option.isNone &&
    nominals.pathFieldKeys.all Option.isNone

def directNominalUIntMaps (schema : List (String × StateKind))
    (nominals : List (String × CollectionNominals)) : List (String × NominalUIntMap) :=
  schema.filterMap fun (name, kind) => do
    let .map .. := kind | none
    let some metadata := nominals.lookup name | none
    let [key] := metadata.pathKeys | none
    if key.isNone && metadata.scalarValue.isNone then none
    else some (name, {key := key, value := metadata.scalarValue})

def directNominalFieldMapLabels (schema : List (String × StateKind))
    (nominals : List (String × CollectionNominals))
    (label : CollectionNominals → Option NominalFieldType) : List (String × String) :=
  schema.filterMap fun (name, kind) => do
    let .map .. := kind | none
    let metadata ← nominals.lookup name
    let nominal ← label metadata
    some (name, nominal.name)

structure CoinBinding where
  owned : _root_.Bool := _root_.Bool.false
  present : Option String := none
  ownWhen : Option String := none
  discarded : _root_.Bool := _root_.Bool.false
  created : _root_.Bool := _root_.Bool.false
  beforeCheckpoint : _root_.Bool := _root_.Bool.false

def CoinBinding.condition (coin : CoinBinding) : Option String :=
  coin.present <|> coin.ownWhen

structure EntryEffects where
  sites : Array (TSyntax `term) := #[]
  rawClaim : _root_.Bool := _root_.Bool.false
  constructing : _root_.Bool := _root_.Bool.false
  sequences : List CallInputView := []
  iterations : Nat := 0
  diagnostics : Array Json := #[]
  env : Bindings
  nominalUIntBindings : CircuitNominalEnv := []
  nominalFieldBindings : List (String × Option NominalFieldType) := []
  nominalUIntCells : List (String × NominalUIntType) := []
  nominalFieldCells : List (String × NominalFieldType) := []
  nominalUIntLists : List (String × NominalUIntType) := []
  nominalCollections : List (String × CollectionNominals) := []
  contractRefBindings : List (String × Name) := []
  contractRefState : List (String × Name) := []
  recordFieldTypes : List (String × List (String × CircuitSourceType)) := []
  recordKeyFieldTypes : List (String × List (String × CircuitSourceType)) := []
  traces : List (String × LeafTrace) := []
  merkleLeafTypes : List (String × MerkleLeafType) := []
  optionalRecordHeads : List OptionalRecordHead := []
  terms : Array (TSyntax `term) := #[]
  spans : Array (TSyntax `term) := #[]
  guards : Array (TSyntax `term) := #[]
  returns : Array (TSyntax `term) := #[]
  returnContractRefs : List (String × Name) := []
  returnNominalUInts : List (String × NominalUIntType) := []
  returnNominalFields : List (String × NominalFieldType) := []
  returnViews : Array (TSyntax `term) := #[]
  nextLocal : Nat := 0
  usedLocalNames : List String := []
  coins : List (String × CoinBinding) := []
  offeredCoins : List String := []
  coinState : List String := []
  unusedCoins : List (TSyntax `ident) := []
  presentCoins : List String := []
  callerValues : List (TSyntax `term) := []
  ownAddresses : List (TSyntax `term) := []

def EntryEffects.addressTraces (state : EntryEffects) : List (String × LeafTrace) :=
  withContractAddresses state.contractRefBindings state.traces

def EntryEffects.scope (state : EntryEffects) : NameScope := {
  bindings := state.env, nominalUInts := state.nominalUIntBindings
  nominalFields := state.nominalFieldBindings, traces := measuredTraces state.addressTraces}

def EntryEffects.plainScope (state : EntryEffects) : NameScope :=
  {bindings := state.env, traces := measuredTraces state.addressTraces}

def elaborateLedgerFieldValues (state : EntryEffects) (payload : TSyntax `nlleaves)
    (fields : List (String × Ty)) (fieldTypes : List (String × CircuitSourceType) := []) :
    CommandElabM (TSyntax `term) := do
  let checked ← checkedLedgerFieldValues state.env payload fields fieldTypes
    state.nominalUIntBindings state.contractRefBindings state.nominalFieldBindings
  let values ← checked.mapM fun (ty, value) => do
    `(Noctium.LedgerFieldExpr.mk $(← tyTerm ty) $value)
  let values := values.toArray
  `(([$values,*] : List Noctium.LedgerFieldExpr))

end Frontend.Core.Internal

/-- The first token of a form. `Syntax.getHead?` returns a whole node that a macro built, so it
cannot answer this. -/
private partial def firstToken? : Syntax → Option Syntax
  | .node _ _ children => children.findSome? firstToken?
  | .missing => none
  | token => some token

namespace Frontend.Core.Internal

def startsWith (word : String) (form : Syntax) : _root_.Bool :=
  (firstToken? form).any (·.isToken word)

/-- The condition of a `when` form: each of them is `when`, the condition, and the operation.
Another shape is refused, so that a new form cannot lose its condition. -/
def whenCondition? (form : Syntax) : CommandElabM (Option (TSyntax `nlexpr)) := do
  unless startsWith "when" form do return none
  let categories := (Parser.parserExtension.getState (← getEnv)).categories
  let isExpression := (categories.find? `nlexpr).any (·.kinds.contains form[1].getKind)
  unless form[0].isAtom && isExpression do
    throwErrorAt form "a `when` form needs its condition directly after `when`"
  return some ⟨form[1]⟩

/-- The guard of one constructor statement, from its `when` condition. -/
def constructorGuardTerm (env : Bindings) (nominalEnv : CircuitNominalEnv)
    (initializer : TSyntax `nlconstructorinit) : CommandElabM (TSyntax `term) := do
  match ← whenCondition? initializer with
  | none => `(none)
  | some condition =>
    `(some $((← checkedIn {bindings := env, nominalUInts := nominalEnv} condition {type := .bool}).term))

def elaborateConstructorRecordListPush (schema : List (String × StateKind))
    (bindings : EntryEffects) (initializer : TSyntax `nlconstructorinit)
    (stateName : TSyntax `ident) (payload : TSyntax `nlleaves) :
    CommandElabM (TSyntax `term) := do
  let destination := stateName.getId.toString
  let guard ← constructorGuardTerm bindings.env bindings.nominalUIntBindings initializer
  let some (.tree (.«list» environment (.structure recordType))) := schema.lookup destination
    | throwErrorAt stateName "constructor record pushFront requires a root record List"
  let fields ← match LedgerValueType.listElementFields environment (.structure recordType) with
    | .ok fields => pure fields
    | .error message => throwErrorAt stateName message
  let values ← elaborateLedgerFieldValues bindings payload fields
    ((bindings.recordFieldTypes.lookup destination).getD [])
  `(Noctium.ConstructorAction.pushRecordList $(stringTerm destination) $values $guard)

def elaborateRecordMapKeyFields (state : EntryEffects) (storage : TSyntax `ident)
    (payload : TSyntax `nlleaves) (fields : List (String × Ty)) : CommandElabM (TSyntax `term) :=
  elaborateLedgerFieldValues state payload fields
    ((state.recordKeyFieldTypes.lookup storage.getId.toString).getD [])

def EntryEffects.collectionNominals (state : EntryEffects) (storage : TSyntax `ident) : CollectionNominals :=
  (state.nominalCollections.lookup storage.getId.toString).getD {}

def checkedRootMapKey (state : EntryEffects) (storage : TSyntax `ident)
    (key : TSyntax `nlexpr) (ty : Ty) : CommandElabM (TSyntax `term) :=
  checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings key
    {type := ty, nominalUInt := (state.collectionNominals storage).pathKeys.head?.join,
      nominalField := (state.collectionNominals storage).pathFieldKeys.head?.join}
    state.nominalFieldBindings

def lowerMapPath (state : EntryEffects) (storage : TSyntax `ident) (schema : LedgerValueType)
    (keys : List (TSyntax `nlexpr)) : CommandElabM (List (TSyntax `term) × LedgerValueType) :=
  if let .numberedSet ty := schema then do
    let members := LedgerValueType.map ty (.scalar (.uint (2 ^ 64 - 1)))
    let [key] := keys | do
      let (path, result) ← lowerTreePath state.env members keys
      return ((← numberedComponent 1) :: path, result)
    let value ← checkedRootMapKey state storage key ty
    let memberKey ← `(Noctium.PathKey.mk $(← tyTerm ty) $value)
    return ([← numberedComponent 1, memberKey], .scalar (.uint (2 ^ 64 - 1)))
  else lowerTreePath state.env schema keys state.nominalUIntBindings
    (state.collectionNominals storage).pathKeys (state.collectionNominals storage).pathFieldKeys
    state.nominalFieldBindings

def lowerListPath (schema : List (String × StateKind)) (state : EntryEffects)
    (path : TSyntax `nlpath) :
    CommandElabM (TSyntax `ident × TSyntax `term × Types.CompositeEnv ×
      Types.CompositeType × List (String × Ty)) := do
  let (storage, sourceKeys) ← sourcePathParts path
  unless sourceKeys.length ≤ 13 do
    throwErrorAt path "List paths support at most 13 map keys in '{storage.getId}'"
  let treeSchema ← treeStateSchema schema storage
  let (keys, value) ← lowerMapPath state storage treeSchema sourceKeys
  let .«list» environment type := value
    | throwErrorAt path "List operation path must select a List value"
  let fields ← match LedgerValueType.listElementFields environment type with
    | .ok fields => pure fields
    | .error message => throwErrorAt path message
  pure (storage, ← pathKeysTerm keys, environment, type, fields)

def counterPathTerm (state : EntryEffects) (storage : TSyntax `ident) (schema : LedgerValueType)
    (keys : List (TSyntax `nlexpr)) : CommandElabM (TSyntax `term) := do
  if let .numberedSet _ := schema then
    unless keys.isEmpty do throwError "NumberedSet counter requires a root path"
    return ← pathKeysTerm [← numberedComponent 0]
  let (path, result) ← lowerMapPath state storage schema keys
  let .counter := result | throwError "Counter operation path must select a Counter value"
  pathKeysTerm path

def lowerMapEntryPath (state : EntryEffects) (storage : TSyntax `ident) (schema : LedgerValueType)
    (keys : List (TSyntax `nlexpr)) : CommandElabM (TSyntax `term × LedgerValueType) :=
  if let .numberedSet ty := schema then do
    let [key] := keys | throwErrorAt storage "NumberedSet requires one key"
    let value ← checkedRootMapKey state storage key ty
    let memberKey ← `(Noctium.PathKey.mk $(← tyTerm ty) $value)
    return (← pathKeysTerm [← numberedComponent 1, memberKey], .map ty (.scalar (.uint (2 ^ 64 - 1))))
  else lowerCollectionEntryPath state.env schema keys state.nominalUIntBindings
    (state.collectionNominals storage).pathKeys (state.collectionNominals storage).pathFieldKeys
    state.nominalFieldBindings

def checkedMapValue (state : EntryEffects) (storage : TSyntax `ident)
    (value : TSyntax `nlexpr) (ty : Ty) : CommandElabM (TSyntax `term) :=
  let nominals := state.collectionNominals storage
  checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings value
    {type := ty, nominalUInt := nominals.scalarValue, nominalField := nominals.scalarFieldValue}
    state.nominalFieldBindings

/-- The address type of an expression, or `none` for raw Bytes32. -/
def nominalBytes32Of (state : EntryEffects) (expression : TSyntax `nlexpr)
    (operation : String) : CommandElabM (Option NominalBytes32) := do
  let source := readTree expression
  let value ← try walk state.plainScope source
    catch _ => walk (state.scope.towards expression {type := .bytes 32}) source
  match value.top.trace.leaf.role with
  | .nominal type => pure (some type)
  | .raw => pure none
  | .undetermined => throwErrorAt expression
      s!"{operation} cannot determine one address type for this value"

def requireNominalBytes32Argument (state : EntryEffects)
    (expression : TSyntax `nlexpr) (expected : NominalBytes32) (branch : String) :
    CommandElabM Unit := do
  let some actual ← nominalBytes32Of state expression s!"PublicAddress.{branch}"
    | throwErrorAt expression
        s!"PublicAddress.{branch} requires a nominal {expected.displayName} value"
  unless actual == expected do
    throwErrorAt expression
      s!"PublicAddress.{branch} expects {expected.displayName}, got {actual.displayName}"

partial def boolLiteralValue? (expression : TSyntax `nlexpr) : Option _root_.Bool :=
  match expression with
  | `(nlexpr| true) => some _root_.Bool.true
  | `(nlexpr| false) => some _root_.Bool.false
  | `(nlexpr| disclose($value)) => boolLiteralValue? value
  | _ => none

def checkUnshieldedRecipientTag (state : EntryEffects)
    (isContract recipient : TSyntax `nlexpr) : CommandElabM Unit := do
  match ← nominalBytes32Of state recipient "claimUnshieldedCoinSpend" with
  | none => pure ()
  | some .zswapCoinPublicKey =>
    throwErrorAt recipient
      "claimUnshieldedCoinSpend cannot use a ZswapCoinPublicKey recipient"
  | some nominal =>
    let expectedContract := nominal == .contractAddress
    let some actualContract := boolLiteralValue? isContract
      | throwErrorAt isContract
          "claimUnshieldedCoinSpend needs a literal tag for a nominal recipient; use claimUnshieldedCoinSpendTo"
    unless actualContract == expectedContract do
      let expectedBranch := if expectedContract then "true for ContractAddress" else "false for UserAddress"
      throwErrorAt isContract
        s!"claimUnshieldedCoinSpend tag must be {expectedBranch}"

def addNominalBytes32Binding (state : EntryEffects) (name : String)
    (type : NominalBytes32) : EntryEffects :=
  {state with traces := (name, .ofRole (.nominal type)) :: state.traces}

def effectGuardTerm (state : EntryEffects) (parent : Option (TSyntax `term))
    (effect : TSyntax `nleffect) : CommandElabM (TSyntax `term) := do
  let explicit ← match ← whenCondition? effect with
    | none => pure none
    | some condition => pure (some (← checkedSourceValue state.env state.nominalUIntBindings
        state.contractRefBindings condition {type := .bool} state.nominalFieldBindings))
  match parent, explicit with
  | none, none => `(none)
  | none, some condition => `(some $condition)
  | some parent, none => `(some $parent)
  | some parent, some condition =>
    `(some (Noctium.GuardedExpression.activityGuardWithin $parent $condition))

end Frontend.Core.Internal

end Noctium
