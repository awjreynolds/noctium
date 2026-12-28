import Noctium.EntryPointHash
import Noctium.IR.Circuit
import Noctium.IR.Effect

namespace Noctium

inductive StateKind where
  | cell (valueTy : Ty)
  | map (keyTy valueTy : Ty)
  | tree (value : LedgerValueType)
  | merkleTree (depth : Nat)
  | historicMerkleTree (depth : Nat)
  /-- UTF-8 FAB state metadata. This value is host/deployment-only and never a circuit Ty. -/
  | opaqueString
  deriving Repr, BEq, DecidableEq

def StateKind.pathSchema : StateKind → Option LedgerValueType
  | .map keyTy valueTy => some (.map keyTy (.scalar valueTy))
  | .tree schema => some schema
  | _ => none

/-- Collections with a native empty deployment value. -/
def StateKind.isDefaultEmptyRoot : StateKind → Bool
  | .tree (.numberedSet _) | .tree .counter | .tree (.map ..) | .tree (.set _) | .tree (.recordSet _ _) | .tree (.recordMapKey _ _ _) |
      .tree (.recordMapComposite _ _ _ _) |
      .tree (.«list» _ (.scalar _)) => true
  | _ => false

def StateKind.validateCollectionPath (kind : StateKind) (keys : List PathKey) :
    Except String Unit := do
  if keys.length >= 16 then throw "collection path exceeds the native index limit of 15 keys"
  let some schema := kind.pathSchema | throw "path must select a Map or Set"
  let selected ← schema.resolvePath keys
  unless selected.isCollection do
    throw "path must select a Map or Set"

def StateKind.merkleTreeDepth? : StateKind → Option Nat
  | .merkleTree depth | .historicMerkleTree depth => some depth
  | _ => none

def StateKind.isHistoricMerkleTree : StateKind → Bool
  | .historicMerkleTree _ => true
  | _ => false

structure StateDecl where
  name : String
  kind : StateKind
  sealed : Bool := false
  span : SourceSpan := {}
  deriving Repr

inductive ConstructorType where
  | scalar (ty : Ty)
  | opaqueString
  deriving Repr, BEq, DecidableEq

structure ConstructorProjection where
  name : String
  /-- Expanded checked leaf ordinal in the aggregate's declaration order. -/
  index : Nat
  type : Ty
  deriving Repr, BEq, DecidableEq

inductive ConstructorParameterType where
  | scalar (ty : Ty)
  | opaqueString
  | aggregate (environment : Types.CompositeEnv) (type : Types.CompositeType)
      (projections : List ConstructorProjection)
  deriving Repr, BEq, DecidableEq

private def constructorAggregateLayoutLeafTypes : Nat → Types.Layout → Except String (List Ty)
  | 0, _ => throw "constructor aggregate traversal exhausted checked fuel"
  | fuel + 1, layout => do
    match layout with
    | .structure _ fields =>
      pure (← fields.mapM fun (_, field) => constructorAggregateLayoutLeafTypes fuel field).flatten
    | .tuple items =>
      pure (← items.mapM (constructorAggregateLayoutLeafTypes fuel)).flatten
    | .scalar .nativeField => pure [.native]
    | .scalar .booleanField => pure [.bool]
    | .scalar (.boundedUnsignedField maximum) => pure [.uint maximum]
    | .unit | .scalar (.enumTagField _) | .scalar .byteField | .opaque _ | .curve _ |
      .vector _ _ | .bytes _ _ | .enumeration .. =>
      throw "constructor aggregate supports only nested records, tuples, Native, Bool, and UInt leaves"

namespace ConstructorParameterType

/-- Compile a named constructor record through the complete composite checker,
then return its scalar leaf types in expanded declaration order. -/
def checkedAggregateLeafTypes (environment : Types.CompositeEnv)
    (type : Types.CompositeType) :
    Except String (Types.CheckedLayout Types.defaultLimits × List Ty) := do
  let checked ← (Types.checkedExpansion Types.defaultLimits environment type).mapError (·.message)
  match checked.value with
  | .structure _ _ => pure ()
  | _ => throw "constructor aggregate parameter must be a named record"
  let leafTypes ← constructorAggregateLayoutLeafTypes
    (checked.layoutNodes + 1) checked.value
  unless leafTypes.length == checked.expandedLeaves do
    throw "constructor aggregate leaf count differs from its checked layout"
  pure (checked, leafTypes)

end ConstructorParameterType

structure ConstructorParameter where
  name : String
  type : ConstructorParameterType
  deriving Repr

inductive ConstructorValue where
  | scalar {ty : Ty} (value : Expr ty)
  | opaqueStringParameter (name : String)
  | opaqueStringLiteral (value : String)
  deriving Repr

structure ConstructorInitializer where
  state : String
  type : ConstructorType
  value : ConstructorValue
  deriving Repr

structure ConstructorMapInsert where
  state : String
  key : PathKey
  valueType : Ty
  value : Expr valueType
  deriving Repr

structure ConstructorCounterIncrement where
  state : String
  amount : Expr (.uint (2 ^ 32 - 1))
  guard : Option (Expr .bool) := none
  deriving Repr

structure ConstructorSetInsert where
  name : String
  key : PathKey
  guard : Option (Expr .bool) := none
  deriving Repr

structure ConstructorOrderedMapInsert where
  state : String
  key : PathKey
  valueType : Ty
  value : Expr valueType
  guard : Option (Expr .bool) := none
  deriving Repr

structure ConstructorMapMemberInitializer where
  state : String
  map : String
  key : PathKey
  deriving Repr

inductive ConstructorRecordKeyMapValue where
  | scalar (valueType : Ty) (value : Expr valueType)
  | record (valueType : Types.CompositeType) (fields : List LedgerFieldExpr)
  deriving Repr

structure ConstructorRecordKeyMapInsert where
  state : String
  fields : List LedgerFieldExpr
  value : ConstructorRecordKeyMapValue
  guard : Option (Expr .bool) := none
  deriving Repr

structure CallContinuation where
  span : SourceSpan
  index : Nat
  guard : Option (Expr .bool)
  target : Expr (.bytes 32)
  interfaceName : String
  method : String
  arguments : List Output
  results : List (String × Ty)
  opening : String
  wires : List String
  resultGroup : Option String := none
  resultNominals : List (String × String) := []
  deriving Repr

def CallContinuation.resume (site : CallContinuation) : List Output :=
  (site.results.zip site.wires).map fun ((name, ty), wire) =>
    {name, ty, value := .ref wire, span := site.span}

def CallContinuation.inputs (site : CallContinuation) : List Input :=
  {name := site.opening, ty := .native, visibility := .private, span := site.span} ::
    (site.results.zip site.wires).map fun ((_, ty), wire) =>
      {name := wire, ty, visibility := .private, span := site.span}

def CallContinuation.claim (site : CallContinuation) : Effect :=
  .claimContractCall site.target (.bytes32Literal (EntryPointHash.hash site.method))
    (.disclose site.span (.transientHash (.ref site.opening ::
      (site.arguments ++ site.resume).flatMap fun field => field.value.nativeCallFields)))

structure Entrypoint where
  name : String
  circuit : Circuit
  /-- Private Native circuit inputs promoted to the ledger call argument ABI.
  Names retain their order in the call's aligned input value. -/
  callInputs : List String := []
  /-- Logical arguments expanded to Native slots in the call header. -/
  callInputViews : List CallInputView := []
  effects : List Effect := []
  /-- Proof-bound public values returned with the entrypoint call. -/
  returns : List Output := []
  /-- Logical composite returns grouped from their canonical Native fields. -/
  returnViews : List ReturnView := []
  span : SourceSpan := {}
  effectSpans : List SourceSpan := []
  /-- Optional activity guards aligned with `effects`. An empty list preserves
  legacy behavior. -/
  effectGuards : List (Option (Expr .bool)) := []
  continuations : List CallContinuation := []
  deriving Repr

/-- Selected in the explicit call order, independently of transcript declaration order. -/
def Entrypoint.callArguments (entry : Entrypoint) : List Input :=
  entry.callInputs.filterMap fun name => entry.circuit.inputs.find? (·.name == name)

def Entrypoint.effectGuardAt (entry : Entrypoint) (index : Nat) : Option (Expr .bool) :=
  (entry.effectGuards[index]?).getD none

inductive ConstructorAction where
  | step (effect : Effect) (guard : Option (Expr .bool))
  | merkleInsert (state : String) (hash : Expr (.bytes 32)) (index : Option (Expr (.uint (2 ^ 64 - 1))))
  | mapInsert (action : ConstructorOrderedMapInsert)
  | initializeNestedMap (state : String) (owner : PathKey)
  | insertNestedScalarMap (state : String) (owner key : PathKey)
      (valueType : Ty) (value : Expr valueType)
  | initializeCellFromMapMember (action : ConstructorMapMemberInitializer)
  | initializeRecordCell (state : String) (fields : List LedgerFieldExpr)
  | insertRecordKeyMap (insertion : ConstructorRecordKeyMapInsert)
  | insertRecordMap (state : String) (key : PathKey) (fields : List LedgerFieldExpr)
      (guard : Option (Expr .bool))
  | pushRecordList (state : String) (fields : List LedgerFieldExpr) (guard : Option (Expr .bool))
  | insertRecordSet (state : String) (fields : List LedgerFieldExpr) (guard : Option (Expr .bool))
  | counterIncrement (action : ConstructorCounterIncrement)
  | initializeCellFromCounter (state counter : String)
  deriving Repr

structure ConstructorWitness where
  name : String
  type : Ty
  circuit : String
  control : String
  deriving Repr

structure Constructor where
  parameters : List ConstructorParameter := []
  initializers : List ConstructorInitializer := []
  mapInserts : List ConstructorMapInsert := []
  counterIncrements : List ConstructorCounterIncrement := []
  setInserts : List ConstructorSetInsert := []
  actions : List ConstructorAction := []
  witness : Option ConstructorWitness := none
  deriving Repr

structure Contract where
  name : String
  state : List StateDecl := []
  constructor : Option Constructor := none
  entrypoints : List Entrypoint := []
  span : SourceSpan := {}
  deriving Repr

end Noctium
