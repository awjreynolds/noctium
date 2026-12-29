import Noctium.Helpers.Program

namespace Noctium.Helpers.Specialization

open Noctium

/-- The two compile-time generic argument kinds supported by source specialization. -/
inductive Kind where
  | type
  | natural
  deriving Repr, BEq, DecidableEq, Inhabited

structure TypeParameter where
  name : String
  kind : Kind
  deriving Repr, BEq, Inhabited

inductive Natural where
  | literal (value : Nat)
  | parameter (name : String)
  | add (left right : Natural)
  | multiply (left right : Natural)
  deriving Repr, BEq, Inhabited

mutual
  inductive GenericType where
    | unit
    | native
    | bool
    | opaqueBytes
    | opaqueString
    | jubjubScalar
    | jubjubPoint
    | uint (maximum : Natural)
    | parameter (name : String)
    | tuple (items : List GenericType)
    | structure (id : Types.DeclId) (arguments : List Argument)
    | enumeration (id : Types.DeclId)
    | vector (length : Natural) (element : GenericType)
    | bytes (length : Natural)
    | foreign (kind : Foreign.Kind)
    | alias (id : Types.DeclId) (arguments : List Argument)

  inductive Argument where
    | type (value : GenericType)
    | natural (value : Natural)
end

deriving instance Repr, BEq, Inhabited for GenericType, Argument

structure Structure where
  id : Types.DeclId
  parameters : List TypeParameter := []
  fields : List (String × GenericType) := []
  span : SourceSpan := {}
  deriving Repr, Inhabited

structure Alias where
  id : Types.DeclId
  parameters : List TypeParameter := []
  value : GenericType
  span : SourceSpan := {}
  deriving Repr, Inhabited

inductive Term where
  | unit
  | native (number : Nat)
  | bool (value : Bool)
  | uint (maximum : Natural) (number : Nat)
  | ref (name : String)
  | binary (op : ScalarPolicy.Binary) (left right : Term)
  | boolAnd (left right : Term)
  | boolOr (left right : Term)
  | boolXor (left right : Term)
  | foreignConstant (kind : Foreign.Kind) (encoding : List Nat)
  | curve (operation : Helpers.CurveOp) (arguments : List Term)
  | bytes (operation : Helpers.BytesOp) (arguments : List Term)
  | ult (left right : Term)
  | eq (left right : Term)
  | cast (target : GenericType) (value : Term)
  | disclose (span : SourceSpan) (value : Term)
  | select (condition yes no : Term)
  | ite (condition yes no : Term)
  | andThen (left right : Term)
  | orElse (left right : Term)
  | witness (name : String) (type : GenericType)
  | witnessCall (site name : String) (arguments : List Term)
  | poseidon2 (domain : Nat) (left right : Term)
  /-- Calls name a source declaration identity, so specialization never resolves
  a generated call through a runtime-signature overload group. -/
  | call (target : DeclarationId) (arguments : List Argument) (values : List Term)
  | composite (type : GenericType) (leaves : List Term)
  | project (value : Term) (projection : Types.Projection)
  | index (value index : Term)
  | effect (kind : EffectKind) (label : String) (result : Term)
  | at (span : SourceSpan) (value : Term)
  deriving Repr, Inhabited

inductive Statement where
  | bind (name : String) (type : GenericType) (value : Term)
  | evaluate (value : Term)
  | assert (condition : Term)
  | «return» (value : Option Term := none)
  | branch (condition : Term) (yes no : List Statement)
  | forRange (index : String) (start stop : Natural) (body : List Statement)
  | stage (capability key : String) (type : GenericType) (value : Term)
  | emitEvent (kind : EventKind) (payload : Term)
  | claimShielded (kind : ShieldedClaimKind) (digest : Term)
  | claimContractCall (address entryPointHash commitment : Term)
  deriving Repr, Inhabited

structure Declaration where
  id : DeclarationId
  name : String
  parameters : List TypeParameter := []
  values : List (String × GenericType) := []
  result : GenericType := .unit
  body : List Statement := []
  declaredPure : Bool := false
  span : SourceSpan := {}
  deriving Repr, Inhabited

structure ExportInput where
  name : String
  type : GenericType
  visibility : Visibility
  span : SourceSpan := {}
  deriving Repr, Inhabited

structure Export where
  name : String
  target : DeclarationId
  arguments : List Argument := []
  inputs : List ExportInput := []
  packedByteReturnPaths : List (List String) := []
  span : SourceSpan := {}
  deriving Repr, Inhabited

/-- `base` supplies concrete scopes and already checked, non-generic composite
declarations. All functions in this program live in `declarations`. -/
structure Program where
  base : Helpers.Program := {}
  structures : List Structure := []
  aliases : List Alias := []
  /-- Distinct aggregate identities, specialized by the same arguments as generic structs.
  The existing `aliases` collection stays transparent. -/
  nominalAliases : List Alias := []
  declarations : List Declaration := []
  exports : List Export := []
  deriving Repr

structure Limits where
  maxSpecializations : Nat := 256
  maxTypeSpecializations : Nat := 256
  maxSourceNodes : Nat := 16384
  maxSourceDepth : Nat := 128
  maxSpecializationDepth : Nat := 64
  maxExpandedNodes : Nat := 65536
  maxTypeArguments : Nat := 64
  maxNaturalValue : Nat := ScalarPolicy.maxUint
  deriving Repr, Inhabited

inductive SpecializationArgument where
  | type (value : Types.CompositeType)
  | natural (value : Nat)
  deriving Repr, BEq, Inhabited

structure Key where
  declaration : DeclarationId
  arguments : List SpecializationArgument
  deriving Repr, BEq, Inhabited

structure Instance where
  key : Key
  target : DeclarationId
  name : String
  deriving Repr, BEq, Inhabited

structure Result where
  program : Helpers.Program
  exportName : String
  instances : List Instance
  deriving Repr

/-- One bounded specialization session for a selected set of source exports.
All roots share the declaration and type caches, and exports are processed by
name so caller order does not affect generated declaration identities. -/
structure BatchResult where
  program : Helpers.Program
  exportNames : List String
  sourceExports : List (String × String)
  instances : List Instance
  deriving Repr

/-- A requested monomorphic export may override its source export's generic
arguments and output name. Module expansion uses the source name and arguments
while keeping generated names tied to declaration identity. -/
structure ExportRequest where
  sourceExport : String
  outputName : String
  arguments : List Argument
  span : SourceSpan := {}
  deriving Repr, Inhabited

end Noctium.Helpers.Specialization
