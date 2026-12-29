import Noctium.Modules.Definition
import Noctium.Modules.Limits

namespace Noctium.Modules

open Lean Noctium.Helpers.Specialization Noctium.Modules.Internal

/-- The canonical specialization identity. Arguments are ordered, normalized,
and structural. -/
structure ModuleKey where
  sourceName : Name
  arguments : List SpecializationArgument
  /-- Checked reachable layouts for type arguments, aligned with `arguments`.
  Scalar and otherwise closed types use `none`. -/
  typeEnvironments : List (Option Types.CompositeEnv) := []
  deriving Repr, BEq, Inhabited

structure MemberIdentity where
  module : ModuleKey
  member : Nat
  kind : MemberKind
  deriving Repr, BEq, Inhabited

structure ViewBinding where
  name : String
  identity : MemberIdentity
  kind : MemberKind
  span : SourceSpan := {}
  deriving Repr, Inhabited

structure ImportedView where
  name : String
  target : ModuleKey
  members : List ViewBinding := []
  span : SourceSpan := {}
  deriving Repr, Inhabited

structure ExportedMember where
  name : String
  identity : MemberIdentity
  kind : MemberKind
  span : SourceSpan := {}
  deriving Repr, Inhabited

structure ModuleInstance where
  key : ModuleKey
  digest : Nat
  members : List Member
  sourceExports : List (Nat × ResolvedSourceExport) := []
  entrypoints : List ModuleEntrypoint := []
  imports : List ImportedView := []
  exports : List ExportedMember := []
  span : SourceSpan := {}
  deriving Repr, Inhabited

structure Expansion where
  root : ModuleKey
  instances : List ModuleInstance := []
  deriving Repr, Inhabited

private def memberKindName : MemberKind → String
  | .state => "state"
  | .helper => "helper"
  | .circuit => "circuit"
  | .witness => "witness"
  | .entrypoint => "entrypoint"
  | .type => "type"
  | .module => "module"

def Internal.memberIdentity (key : ModuleKey) (member : Member) : MemberIdentity :=
  ⟨key, member.id, member.kind⟩

def Internal.lookupInstance (instances : List ModuleInstance) (key : ModuleKey) :
    Option ModuleInstance := instances.find? (·.key == key)

def Internal.resolveTargetInModule (span : SourceSpan) (key : ModuleKey)
    (members : List Member) (views : List ImportedView) :
    ExportTarget → Except Diagnostic MemberIdentity
  | .localMember id => do
    let some sourceMember := members.find? (·.id == id)
      | fail span s!"unknown local module member '{id}'"
    pure (memberIdentity key sourceMember)
  | .importedMember viewName localName => do
    let some view := views.find? (·.name == viewName)
      | fail span s!"unknown module import view '{viewName}'"
    let some binding := view.members.find? (·.name == localName)
      | fail span s!"module view '{viewName}' does not expose '{localName}'"
    pure binding.identity

def Internal.resolveStateTargetInModule (span : SourceSpan) (key : ModuleKey)
    (members : List Member) (views : List ImportedView) :
    StateTarget → Except Diagnostic MemberIdentity
  | .localMember id => resolveTargetInModule span key members views (.localMember id)
  | .importedMember viewName localName =>
    resolveTargetInModule span key members views (.importedMember viewName localName)

def Expansion.findInstance (expansion : Expansion) (key : ModuleKey) :
    Option ModuleInstance := lookupInstance expansion.instances key

def Expansion.moduleMemberName (expansion : Expansion) (identity : MemberIdentity) :
    Option String := do
  let moduleInstance ← expansion.findInstance identity.module
  if moduleInstance.members.any (fun sourceMember =>
      sourceMember.id == identity.member && sourceMember.kind == identity.kind) then
    pure s!"nlm_{moduleInstance.digest}_{memberKindName identity.kind}_{identity.member}"
  else none

def Expansion.findMember (expansion : Expansion) (identity : MemberIdentity) : Option Member := do
  let moduleInstance ← expansion.findInstance identity.module
  moduleInstance.members.find? fun sourceMember =>
    sourceMember.id == identity.member && sourceMember.kind == identity.kind

/-- Return the checked concrete type carried by the exact exported member.
Aliases and re-exports resolve through their retained `MemberIdentity`. -/
def Expansion.typeInfo (expansion : Expansion) (identity : MemberIdentity) : Option TypeInfo := do
  if identity.kind != .type then none
  let member ← expansion.findMember identity
  member.typeInfo?

/-- Resolve original source program metadata by declaration identity. Imported
and re-exported names point through this lookup without cloning the metadata. -/
def Expansion.sourceExport (expansion : Expansion) (identity : MemberIdentity) :
    Option ResolvedSourceExport := do
  let moduleInstance ← expansion.findInstance identity.module
  let _ ← expansion.findMember identity
  (moduleInstance.sourceExports.find? (·.1 == identity.member)).map (·.2)

def Expansion.stateFieldName (expansion : Expansion) (identity : MemberIdentity) :
    Option String :=
  if identity.kind == .state then expansion.moduleMemberName identity else none

def Expansion.resolveImport (expansion : Expansion) (module : ModuleKey)
    (viewName localName : String) : List ViewBinding := Id.run do
  let some moduleInstance := expansion.findInstance module | return []
  let some view := moduleInstance.imports.find? (·.name == viewName) | return []
  return view.members.filter (·.name == localName)

def Expansion.resolveExport (expansion : Expansion) (module : ModuleKey)
    (exportName : String) : List ExportedMember := Id.run do
  let some moduleInstance := expansion.findInstance module | return []
  return moduleInstance.exports.filter (·.name == exportName)

end Noctium.Modules
