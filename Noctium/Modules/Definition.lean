import Noctium.Helpers.Specialization

namespace Noctium.Modules

open Lean Noctium.Helpers.Specialization

/-- Module members have stable source ordinals assigned by registration. -/
inductive MemberKind where
  | state
  | helper
  | circuit
  | witness
  | entrypoint
  | type
  | module
  deriving Repr, BEq, DecidableEq, Inhabited

inductive MemberVisibility where
  | «private»
  | «public»
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Concrete module types are supplied after issue46 normalization. A source
module may forward one of its own parameters to a nested import. -/
inductive ModuleArgument where
  | typeValue (value : Types.CompositeType)
  | checkedTypeValue (value : Types.CompositeType) (environment : Types.CompositeEnv)
  | typeParameter (name : String)
  | naturalValue (value : Nat)
  | naturalParameter (name : String)
  deriving Repr, Inhabited

inductive ModuleNatural where
  | literal (value : Nat)
  | parameter (name : String)
  deriving Repr, Inhabited

/-- Scalar ledger values and map keys. A map key parameter may also specialize
to a checked named record. -/
inductive ModuleScalarType where
  | native
  | bool
  | uint (maximum : ModuleNatural)
  | parameter (name : String)
  deriving Repr, Inhabited

inductive ModuleStateKind where
  | cell (value : ModuleScalarType)
  | map (key value : ModuleScalarType)
  deriving Repr, Inhabited

/-- An original generic helper source and export. The source constant remains
the compiler's recheck target through aliases and module views. -/
structure SourceExportRef where
  program : Name
  exportName : String
  arguments : List ModuleArgument := []
  span : SourceSpan := {}
  deriving Repr, Inhabited

/-- The same source export after module parameters have been resolved. -/
structure ResolvedSourceExport where
  program : Name
  exportName : String
  arguments : List SpecializationArgument := []
  typeEnvironments : List (Option Types.CompositeEnv) := []
  span : SourceSpan := {}
  deriving Repr, BEq, Inhabited

/-- The generic source declaration for one module type member. `source` owns
the existing generic structure and alias templates. The concrete checked
type and environment are produced for each module specialization. -/
structure TypeTemplate where
  source : Noctium.Helpers.Specialization.Program
  value : GenericType
  nominalUInt? : Option NominalUIntType := none
  /-- Checked nominal Field aliases attached to flat record fields. Paths name
  fields in the specialized record and identities use their canonical source
  names. -/
  nominalFieldPaths : List (List String × String) := []
  span : SourceSpan := {}
  deriving Repr

instance : Inhabited TypeTemplate := ⟨{source := {}, value := .unit}⟩

structure TypeInfo where
  value : Types.CompositeType
  environment : Types.CompositeEnv
  nominalUInt? : Option NominalUIntType := none
  nominalFieldPaths : List (List String × String) := []
  deriving Repr, BEq, DecidableEq

instance : Inhabited TypeInfo := ⟨{value := .unit, environment := {}}⟩

/-- A module type parameter's checked value and the declarations reachable from
that value. Module arguments keep this closure with the nominal type ID. -/
structure ModuleTypeValue where
  value : Types.CompositeType
  environment : Types.CompositeEnv := {}
  deriving Repr, BEq, DecidableEq

instance : Inhabited ModuleTypeValue := ⟨{value := .unit, environment := {}}⟩

structure Member where
  id : Nat
  name : String
  kind : MemberKind
  visibility : MemberVisibility := .«private»
  span : SourceSpan := {}
  sourceExport? : Option SourceExportRef := none
  stateKind? : Option StateKind := none
  stateSchema? : Option ModuleStateKind := none
  sealed : Bool := false
  typeTemplate? : Option TypeTemplate := none
  typeInfo? : Option TypeInfo := none
  /-- A module member names a registered generic module definition. The
  importing module supplies specialization arguments when it selects this
  member as an import target. -/
  moduleTarget? : Option Name := none
  deriving Repr, Inhabited

inductive StateTarget where
  | localMember (member : Nat)
  | importedMember (viewName localName : String)
  deriving Repr, BEq, DecidableEq, Inhabited

structure ConstructorInputBinding where
  state : StateTarget
  parameterName : String := ""
  span : SourceSpan := {}
  /-- Checked record field names paired with constructor parameter names. -/
  recordFields : List (String × String) := []
  deriving Repr, Inhabited

structure OpaqueCellHashReturn where
  name : String
  state : StateTarget
  span : SourceSpan := {}
  deriving Repr, Inhabited

structure StateValueReturn where
  name : String
  state : StateTarget
  span : SourceSpan := {}
  deriving Repr, Inhabited

inductive ModuleMapKey where
  | mk (ty : Ty) (value : Expr ty)
  | argument (name : String) (disclosed : Bool := false)
  deriving Repr

structure MapValueReturn extends StateValueReturn where
  key : ModuleMapKey
  deriving Repr

inductive ModuleEffect where
  | readCell (state : StateTarget) (destination : String) (ty : Ty)
  | readRecordCell (state : StateTarget) (destination : String)
  | readMap (state : StateTarget) (destination : String) (keyTy valueTy : Ty)
      (key : Expr keyTy)
  | require (condition : Expr .bool)
  | writeCell (state : StateTarget) (ty : Ty) (value : Expr ty)
  | writeCellOutput (state : StateTarget) (outputName : String)
  | writeRecordCell (state : StateTarget) (fields : List (String × LedgerFieldExpr))
  | writeCellInput (state : StateTarget) (inputName : String) (disclosed : Bool)
  | writeMapInput (state : StateTarget) (key : ModuleMapKey) (inputName : String) (disclosed : Bool)
  | writeMap (state : StateTarget) (keyTy valueTy : Ty)
      (key : Expr keyTy) (value : Expr valueTy)
  | requireAbsent (state : StateTarget) (keyTy : Ty) (key : Expr keyTy)
  deriving Repr

structure ModuleEffectSpec where
  effect : ModuleEffect
  span : SourceSpan := {}
  guard : Option (Expr .bool) := none
  deriving Repr

structure Selection where
  sourceName : String
  localName : String
  span : SourceSpan := {}
  deriving Repr, Inhabited

/-- Imports may name a registered module directly or select a module member
from an import view declared earlier in the same definition. -/
inductive ImportTarget where
  | registered (sourceName : Name)
  | moduleMember (viewName localName : String)
  deriving Repr, Inhabited

instance : Coe Name ImportTarget where
  coe := .registered

structure Import where
  viewName : String
  target : ImportTarget
  arguments : List ModuleArgument := []
  selections : List Selection := []
  span : SourceSpan := {}
  deriving Repr, Inhabited

inductive ExportTarget where
  | localMember (member : Nat)
  | importedMember (viewName localName : String)
  deriving Repr, BEq, DecidableEq, Inhabited

structure ModuleEntrypoint where
  member : Nat
  name : String
  circuit : ExportTarget
  effects : List ModuleEffectSpec := []
  span : SourceSpan := {}
  opaqueCellHashReturns : List OpaqueCellHashReturn := []
  returns : List Output := []
  cellReturns : List StateValueReturn := []
  mapReturns : List MapValueReturn := []
  callInputs : List String := []
  deriving Repr

structure Export where
  name : String
  target : ExportTarget
  span : SourceSpan := {}
  deriving Repr, Inhabited

/-- Pure source description. Registration supplies the exact Lean constant
identity separately, so display text and view aliases never become identity. -/
structure Definition where
  parameters : List TypeParameter := []
  members : List Member := []
  imports : List Import := []
  exports : List Export := []
  entrypoints : List ModuleEntrypoint := []
  span : SourceSpan := {}
  deriving Repr, Inhabited

structure Registered where
  sourceName : Name
  definition : Definition
  deriving Repr, Inhabited

structure Registry where
  modules : List Registered := []
  deriving Repr, Inhabited

/-- A registered root module and its already normalized specialization args. -/
structure Request where
  sourceName : Name
  arguments : List SpecializationArgument
  constructorInputs : List ConstructorInputBinding := []
  /-- Resolve a local or imported Unit operation for deployment only. -/
  constructorHelper? : Option ExportTarget := none
  deriving Repr, Inhabited

def Internal.lookupRegistered (registry : Registry) (name : Name) : Option Registered :=
  registry.modules.find? (·.sourceName == name)

end Noctium.Modules
