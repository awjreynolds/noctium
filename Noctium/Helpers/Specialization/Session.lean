import Noctium.Helpers.Specialization.GenericProgram

namespace Noctium.Helpers.Specialization

open Noctium

local instance : Inhabited Diagnostic := ⟨{span := {}, message := ""}⟩

def Internal.fail (span : SourceSpan) (message : String) : Except Diagnostic α :=
  .error {span, message := message}

def Internal.resource (span : SourceSpan) (kind : String) : Except Diagnostic α :=
  fail span s!"Noctium specialization resource limit exceeded: {kind}"

abbrev Internal.TypeEnvironment := List (String × Types.CompositeType)
abbrev Internal.NaturalEnvironment := List (String × Nat)

structure Internal.State where
  source : Program := {}
  instances : List Instance := []
  activeDeclarations : List DeclarationId := []
  activeGeneratedNames : List String := []
  activeStructures : List Types.DeclId := []
  activeAliases : List Types.DeclId := []
  structureCache : List ((Types.DeclId × List SpecializationArgument) × Types.DeclId) := []
  aliasCache : List ((Types.DeclId × List SpecializationArgument) × Types.CompositeType) := []
  nominalIds : List (Types.DeclId × (Types.DeclId × List SpecializationArgument)) := []
  declarations : List Helpers.Declaration := []
  aliasConstructors : List ((Nat × Types.CompositeType × Types.CompositeType) × String) := []
  structures : List Types.StructDecl := []
  declarationCosts : List (DeclarationId × Nat) := []
  structureCosts : List (Types.DeclId × Nat) := []
  usedNames : List String := []
  nextOrdinal : Nat := 0
  expandedNodes : Nat := 0
  remainingSteps : Nat
  deriving Inhabited

abbrev Internal.SpecializeM := StateT State (Except Diagnostic)

def Internal.liftError (span : SourceSpan) (value : Except String α) : SpecializeM α := do
  match value with
  | .ok result => pure result
  | .error message => liftM (fail span message)

private def countOfKind (kind : Kind) : List TypeParameter → Nat
  | [] => 0
  | parameter :: rest => (if parameter.kind == kind then 1 else 0) + countOfKind kind rest

def Internal.findDeclaration (program : Program) (id : DeclarationId) : Option Declaration :=
  program.declarations.find? (·.id == id)

def Internal.findStructure (program : Program) (id : Types.DeclId) : Option Structure :=
  program.structures.find? (·.id == id)

def Internal.findAlias (program : Program) (id : Types.DeclId) : Option Alias :=
  (program.aliases ++ program.nominalAliases).find? (·.id == id)

def Internal.resultType (type : Types.CompositeType) : Helpers.ResultType :=
  match type with
  | .unit => .unit
  | .scalar ty => .scalar ty
  | other => .composite other

/-- Only identities allocated for a nominal alias get implicit primitive projections.
Ordinary one-field structures keep their original behavior. -/
def Internal.State.aliasValue? (state : State) (type : Types.CompositeType) : Option Types.CompositeType := do
  let .structure id := type | none
  let (original, _) ← state.nominalIds.lookup id
  guard (state.source.nominalAliases.any (·.id == original))
  let generated ← state.structures.find? (·.id == id)
  let [field] := generated.fields | none
  pure field.type

end Noctium.Helpers.Specialization
