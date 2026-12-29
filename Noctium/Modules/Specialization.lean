import Noctium.Helpers
import Noctium.Modules.Arguments
import Noctium.Modules.ContractPlan

namespace Noctium.Modules

open Lean Noctium.Helpers.Specialization Noctium.Modules.Internal

structure ModuleSpecializationGroup where
  sourceProgram : Name
  requests : List ExportRequest
  /-- Checked external layouts needed to specialize this source's type arguments. -/
  typeEnvironment : Types.CompositeEnv := {}
  deriving Repr, Inhabited

structure SpecializedModule where
  plan : ModuleContractPlan
  batches : List (Name × BatchResult)
  deriving Repr

def SpecializedModule.findBatch (module : SpecializedModule) (sourceProgram : Name) :
    Option BatchResult := (module.batches.find? (·.1 == sourceProgram)).map (·.2)

private partial def genericTypeOfConcrete : Types.CompositeType → Except String GenericType
  | .unit => pure .unit
  | .scalar .native => pure .native
  | .scalar .bool => pure .bool
  | .scalar .opaqueBytes => pure .opaqueBytes
  | .scalar .opaqueString => pure .opaqueString
  | .scalar .jubjubScalar => pure .jubjubScalar
  | .scalar .jubjubPoint => pure .jubjubPoint
  | .scalar (.uint maximum) => pure (.uint (.literal maximum))
  | .scalar (.bytes _) => throw "scalar byte types cannot enter module specialization"
  | .scalar (.foreign kind) => pure (.foreign kind)
  | .tuple items => .tuple <$> items.mapM genericTypeOfConcrete
  | .structure id => pure (.structure id [])
  | .enumeration id => pure (.enumeration id)
  | .vector length element => do
    pure (.vector (.literal length) (← genericTypeOfConcrete element))
  | .bytes length => pure (.bytes (.literal length))

private def genericArgumentOfConcrete : SpecializationArgument → Except String Argument
  | .type value => .type <$> genericTypeOfConcrete value
  | .natural value => pure (.natural (.literal value))

/-- Group specialized circuit requests by exact source program identity. Each
member gets its canonical declaration-derived output name, never an import or
re-export alias. -/
def ModuleContractPlan.specializationGroups (plan : ModuleContractPlan) :
    Except Diagnostic (List ModuleSpecializationGroup) := do
  let mut groups : List ModuleSpecializationGroup := []
  for circuit in plan.circuits do
    let arguments ← (circuit.source.arguments.mapM genericArgumentOfConcrete).mapError fun message =>
      {span := circuit.source.span, message}
    let typeEnvironment ← mergeTypeEnvironments circuit.source.span
      circuit.source.typeEnvironments
    let request : ExportRequest := {
      sourceExport := circuit.source.exportName
      outputName := circuit.outputName
      arguments
      span := circuit.source.span}
    if let some prior := groups.find? (·.sourceProgram == circuit.source.program) then
      if prior.requests.any (·.outputName == request.outputName) then
        fail request.span "duplicate canonical module circuit identity"
      let mergedEnvironment ← mergeCompositeEnvironments circuit.source.span
        prior.typeEnvironment typeEnvironment
      groups := groups.map fun group =>
        if group.sourceProgram == circuit.source.program then
          {group with
            requests := group.requests ++ [request]
            typeEnvironment := mergedEnvironment}
        else group
    else
      groups := groups ++ [{sourceProgram := circuit.source.program, requests := [request], typeEnvironment}]
  let orderedGroups := groups.map fun group => {
    group with
    requests := group.requests.mergeSort fun left right =>
      decide (left.outputName < right.outputName)}
  pure (orderedGroups.mergeSort fun left right => Name.lt left.sourceProgram right.sourceProgram)

private def ModuleContractPlan.checkStateInputs (plan : ModuleContractPlan)
    (batches : List (Name × BatchResult)) : Except Diagnostic ModuleContractPlan := do
  let entrypoints ← plan.entrypoints.mapM fun operation => do
    if operation.stateInputChecks.isEmpty then return operation
    let some source := plan.circuits.find? (·.identity == operation.circuit)
      | fail operation.span "module state input circuit source is missing"
    let some batch := batches.lookup source.source.program
      | fail operation.span "module state input specialization is missing"
    let some signature := batch.program.exports.find? (·.name == source.outputName)
      | fail operation.span "module state input export is missing"
    for checked in operation.stateInputChecks do
      match checked with
      | .scalar name ty span stateKind =>
        let some input := signature.inputs.find? (·.name == name)
          | fail span s!"module scalar {stateKind} input '{name}' must be a scalar circuit input"
        unless input.visibility == .private do
          fail span s!"module scalar {stateKind} input '{name}' must be a private circuit input"
        unless input.ty == ty do
          fail span s!"module scalar {stateKind} input '{name}' does not match the checked {stateKind} type"
      | .record view layout span stateKind =>
        let name := view.name
        let some input := signature.compositeInputs.find? (·.name == name)
          | fail span s!"module record {stateKind} input '{name}' must be a checked aggregate argument"
        unless input.visibility == .private do
          fail span s!"module record {stateKind} input '{name}' must be a private circuit input"
        unless Types.CompositeType.fingerprint batch.program.composites input.type == layout do
          fail span s!"module record {stateKind} input '{name}' does not match the checked {stateKind} layout"
    pure {operation with stateInputChecks := []}
  let some helper := plan.constructorHelper? | return {plan with entrypoints}
  let some source := plan.circuits.find? (·.identity == helper.circuit)
    | fail helper.span "constructor helper source is missing"
  let some batch := batches.lookup source.source.program
    | fail helper.span "constructor helper specialization is missing"
  unless source.kind == .circuit && helper.returns.isEmpty && helper.returnViews.isEmpty &&
      helper.callInputs.isEmpty && helper.callInputViews.isEmpty && helper.stateInputChecks.isEmpty do
    fail helper.span "module constructor requires a Unit circuit with public scalar inputs"
  let ctor ← Helpers.compileConstructor batch.program source.outputName plan.state
    helper.effects helper.effectGuards
  pure {plan with entrypoints, constructor? := some ctor, constructorHelper? := none}

/-- Specialize the exact grouped source requests from an already expanded
contract plan. Each source group shares the issue46 helper and type caches. -/
def ModuleContractPlan.specializeWithSources (plan : ModuleContractPlan)
    (specializationLimits : Noctium.Helpers.Specialization.Limits)
    (sources : List (Name × Noctium.Helpers.Specialization.Program)) :
    Except Diagnostic SpecializedModule := do
  if sources.length > 256 then resource {} "source program count"
  unless (sources.map (·.1)).eraseDups.length == sources.length do
    fail {} "duplicate source program identity in module request"
  let groups ← plan.specializationGroups
  let mut batches : List (Name × BatchResult) := []
  for group in groups do
    let some (_, source) := sources.find? (·.1 == group.sourceProgram)
      | fail {} s!"missing registered generic source program '{sourceSpanName group.sourceProgram}'"
    let composites ← mergeCompositeEnvironments {} source.base.composites group.typeEnvironment
    let source := {source with base := {source.base with composites}}
    let batch ← Noctium.Helpers.Specialization.specializeRequestsWithLimits
      specializationLimits source group.requests
    batches := batches ++ [(group.sourceProgram, batch)]
  pure {plan := ← plan.checkStateInputs batches, batches}

end Noctium.Modules
