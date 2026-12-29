import Noctium.Helpers.Specialization.DeclarationInstances
import Noctium.Helpers.Specialization.SignatureArtifact
import Noctium.Helpers.Specialization.SourceChecks

namespace Noctium.Helpers.Specialization

open Noctium
open Noctium.Helpers.Specialization.Internal

private def initialOrdinal (program : Program) : Nat :=
  ((program.declarations.map (·.id.ordinal) ++ program.base.declarations.map (·.id.ordinal)).foldl max 0).succ

private def sourceNames (program : Program) : List String :=
  program.declarations.map (·.name) ++ program.base.scopes.flatMap (·.values)

structure SpecializedType where
  value : Types.CompositeType
  environment : Types.CompositeEnv
  deriving Repr

instance : Inhabited SpecializedType := ⟨{value := .unit, environment := {}}⟩

/-- Resolve one generic type template with concrete surrounding arguments.
The result retains checked composite declarations produced while expanding
generic structures, so callers can use the type in a consuming signature. -/
def specializeTypeWithEnvironment (limits : Limits) (source : Program)
    (types : List (String × Types.CompositeType)) (naturals : List (String × Nat))
    (value : GenericType) : Except Diagnostic SpecializedType := do
  let (declarationCosts, structureCosts) ← preflight limits source
  let initial : State := {
    source
    declarationCosts
    structureCosts
    usedNames := sourceNames source
    nextOrdinal := initialOrdinal source
    remainingSteps := limits.maxExpandedNodes}
  let (value, state) ← (normalizeType limits {} types naturals value).run initial
  let environment := state.compositeEnv.reachable value
  match value with
  | .scalar .opaqueBytes | .scalar .opaqueString => pure {value, environment}
  | _ =>
    match Types.checkedLayout Types.defaultLimits environment value with
    | .ok _ => pure {value, environment}
    | .error diagnostic => fail diagnostic.span diagnostic.message

/- Specialize requested exports in one bounded session. The declaration and
type caches are shared across roots. Output names are sorted before expansion,
so the same request set produces the same generated declaration IDs regardless
of caller order. -/
def specializeRequestsWithLimits (limits : Limits) (source : Program)
    (requests : List ExportRequest) : Except Diagnostic BatchResult := do
  if requests.isEmpty then fail {} "specialization batch requires at least one export"
  let (declarationCosts, structureCosts) ← preflight limits source
  if requests.length > limits.maxSpecializations then
    resource {} "specialization batch export count"
  unless uniqueNames (requests.map (·.outputName)) do
    fail {} "duplicate output name in specialization batch"
  let mut remainingNodes := limits.maxSourceNodes
  let mut entries : List (ExportRequest × Export) := []
  for request in requests do
    textLimit request.span request.outputName
    if request.arguments.length > limits.maxTypeArguments then
      resource request.span "generic argument count"
    let used ← scanNodes limits request.span remainingNodes
      (request.arguments.map SourceNode.argument)
    remainingNodes := remainingNodes - used
    let some sourceEntry := source.exports.find? (·.name == request.sourceExport)
      | fail request.span s!"unknown generic helper entrypoint '{request.sourceExport}'"
    let some _ := findDeclaration source sourceEntry.target
      | fail sourceEntry.span "unknown generic declaration identity"
    let entry : Export := {
      sourceEntry with
      name := request.outputName
      arguments := request.arguments
      span := request.span}
    entries := entries ++ [(request, entry)]
  let orderedEntries := entries.mergeSort fun left right =>
    decide (left.1.outputName < right.1.outputName)
  let initial : State := {
    source
    declarationCosts
    structureCosts
    usedNames := sourceNames source
    nextOrdinal := initialOrdinal source
    remainingSteps := limits.maxExpandedNodes}
  let action : SpecializeM (List Helpers.Export) := do
    let mut generatedExports : List Helpers.Export := []
    for (_, entry) in orderedEntries do
      let some targetDeclaration := findDeclaration source entry.target
        | liftM (fail entry.span "unknown generic declaration identity")
      let (keyArguments, typeEnv, naturalEnv) ← bindArguments limits entry.span
        targetDeclaration.parameters entry.arguments [] []
      let targetInstance ← specializeInstance limits entry.span targetDeclaration
        keyArguments typeEnv naturalEnv
      let mut scalarInputs : List Noctium.Input := []
      let mut compositeInputs : List Helpers.AggregateInput := []
      for input in entry.inputs do
        let type ← normalizeType limits input.span typeEnv naturalEnv input.type
        match type with
        | .scalar scalarTy => do
          let concreteInput : Noctium.Input := {
            name := input.name
            ty := scalarTy
            visibility := input.visibility
            span := input.span}
          scalarInputs := scalarInputs ++ [concreteInput]
        | compositeTy => do
          let concreteInput : Helpers.AggregateInput := {
            name := input.name
            type := compositeTy
            visibility := input.visibility
            span := input.span}
          compositeInputs := compositeInputs ++ [concreteInput]
      generatedExports := generatedExports ++ [
        ⟨entry.name, targetInstance.target, scalarInputs, compositeInputs,
          entry.packedByteReturnPaths, [], entry.span⟩]
    pure generatedExports
  let (generatedExports, state) ← action.run initial
  let concrete : Helpers.Program := {
    source.base with
    declarations := state.declarations
    exports := generatedExports
    composites := state.compositeEnv}
  let analysisLimits : Helpers.Limits := {maxExpandedNodes := limits.maxExpandedNodes}
  match Helpers.analyzeWithLimits analysisLimits concrete with
  | .error diagnostic => .error diagnostic
  | .ok _ => pure {
      program := concrete
      exportNames := orderedEntries.map (·.1.outputName)
      sourceExports := orderedEntries.map fun (request, _) =>
        (request.outputName, request.sourceExport)
      instances := state.instances}

/-- Select source exports by name while sharing one bounded specialization
session. Use `specializeRequestsWithLimits` to supply module identities and
normalized module arguments explicitly. -/
def specializeBatchWithLimits (limits : Limits) (source : Program)
    (exportNames : List String) : Except Diagnostic BatchResult := do
  if exportNames.isEmpty then fail {} "specialization batch requires at least one export"
  unless uniqueNames exportNames do fail {} "duplicate source export in specialization batch"
  let mut requests : List ExportRequest := []
  for exportName in exportNames do
    let some entry := source.exports.find? (·.name == exportName)
      | fail {} s!"unknown generic helper entrypoint '{exportName}'"
    requests := requests ++ [{
      sourceExport := exportName
      outputName := exportName
      arguments := entry.arguments
      span := entry.span}]
  specializeRequestsWithLimits limits source requests

/-- Specialize one concrete export into the ordinary monomorphic
`Helpers.Program`. The single-export API shares the batch implementation. -/
def specializeWithLimits (limits : Limits) (source : Program) (exportName : String) :
    Except Diagnostic Result := do
  let batch ← specializeBatchWithLimits limits source [exportName]
  pure {program := batch.program, exportName, instances := batch.instances}

def specialize (source : Program) (exportName : String) : Except Diagnostic Result :=
  specializeWithLimits {} source exportName

def specializeBatch (source : Program) (exportNames : List String) :
    Except Diagnostic BatchResult :=
  specializeBatchWithLimits {} source exportNames

end Noctium.Helpers.Specialization
