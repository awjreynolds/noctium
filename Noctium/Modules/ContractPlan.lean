import Noctium.Modules.Operation

namespace Noctium.Modules

open Noctium.Modules.Internal

structure ModuleCircuitSource where
  identity : MemberIdentity
  outputName : String
  source : ResolvedSourceExport
  kind : MemberKind
  deriving Repr

structure ModuleContractPlan where
  root : ModuleKey
  state : List StateDecl
  entrypoints : List ResolvedEntrypoint
  circuits : List ModuleCircuitSource
  constructor? : Option Constructor := none
  constructorHelper? : Option ResolvedEntrypoint := none
  deriving Repr

private def validateConstructorParameter (span : SourceSpan) (name : String) :
    Except Diagnostic Unit := do
  validText span name
  unless Types.validFieldName name do
    fail span s!"invalid module constructor parameter '{name}'"

private def resolveScalarConstructorInput (span : SourceSpan) (fieldName parameterName : String)
    (ty : Ty) : Except Diagnostic (ConstructorParameter × ConstructorInitializer) := do
  validateConstructorParameter span parameterName
  let (parameterType, initializerType, initializerValue) :
      ConstructorParameterType × ConstructorType × ConstructorValue := match ty with
    | .opaqueString => (.opaqueString, .opaqueString, .opaqueStringParameter parameterName)
    | _ => (.scalar ty, .scalar ty, .scalar (.ref parameterName : Expr ty))
  pure (
    {name := parameterName, type := parameterType},
    {state := fieldName, type := initializerType, value := initializerValue})

private def resolveConstructorInputs (expansion : Expansion) (root : ModuleInstance)
    (bindings : List ConstructorInputBinding) :
    Except Diagnostic (Option Constructor × List MemberIdentity) := do
  let mut parameters : List ConstructorParameter := []
  let mut initializers : List ConstructorInitializer := []
  let mut actions : List ConstructorAction := []
  let mut identities : List MemberIdentity := []
  for binding in bindings do
    let (identity, fieldName, kind) ← resolveContractState expansion root binding.span binding.state
    if identities.contains identity then
      fail binding.span s!"duplicate module constructor initializer for '{fieldName}'"
    let newParameters ← match kind with
      | .cell ty => do
        unless binding.recordFields.isEmpty do
          fail binding.span "scalar module constructor inputs use a single parameter"
        let (parameter, initializer) ←
          resolveScalarConstructorInput binding.span fieldName binding.parameterName ty
        initializers := initializers ++ [initializer]
        pure [parameter]
      | .tree (.composite environment type) => do
        unless binding.parameterName.isEmpty do
          fail binding.span "record module constructor inputs use named field parameters"
        let fields ← match LedgerValueType.cellRecordFields environment type with
          | .ok fields => pure fields
          | .error message => fail binding.span message
        let ordered ← orderRecordFields binding.span fields binding.recordFields
        let params : List ConstructorParameter ← ordered.mapM fun (ty, name) => do
          validateConstructorParameter binding.span name
          pure {name, type := .scalar ty}
        let values := ordered.map fun (ty, name) => LedgerFieldExpr.mk ty (.ref name)
        actions := actions ++ [.initializeRecordCell fieldName values]
        pure params
      | _ => fail binding.span "module constructor inputs require a scalar or record root Cell"
    for parameter in newParameters do
      if let some previous := parameters.find? (·.name == parameter.name) then
        unless previous.type == parameter.type do
          fail binding.span s!"module constructor parameter '{parameter.name}' has conflicting cell types"
      else
        parameters := parameters ++ [parameter]
    identities := identities ++ [identity]
  let constructor? := if bindings.isEmpty then none else
    some {parameters, initializers, actions : Constructor}
  pure (constructor?, identities)

/-- Build canonical state declarations and entrypoint templates for one module
root. The frontend attaches checked monomorphic circuit values before creating
the ordinary `Contract` consumed by existing analysis and native lowering. -/
def Expansion.contractPlan (expansion : Expansion) (root : ModuleKey)
    (constructorInputs : List ConstructorInputBinding := [])
    (constructorHelper : Option ExportTarget := none) :
    Except Diagnostic ModuleContractPlan := do
  if constructorInputs.length > 64 then resource {} "module constructor input count"
  let some rootInstance := expansion.findInstance root
    | fail {} "unknown root module specialization"
  let (constructor?, constructorStateIdentities) ←
    resolveConstructorInputs expansion rootInstance constructorInputs
  let exportedEntrypoints := rootInstance.exports.filter (·.kind == .entrypoint)
  if exportedEntrypoints.isEmpty then
    fail rootInstance.span "module root exposes no entrypoints"
  let mut resolvedEntrypoints := []
  for exported in exportedEntrypoints do
    resolvedEntrypoints := resolvedEntrypoints ++
      [← expansion.resolveEntrypoint root exported.name]
  resolvedEntrypoints := resolvedEntrypoints.mergeSort fun left right =>
    decide (left.name < right.name)
  let constructorHelper? ← constructorHelper.mapM fun target => do
    if constructor?.isSome then fail rootInstance.span "duplicate constructor declaration"
    let identity ← resolveTargetInModule rootInstance.span root rootInstance.members rootInstance.imports target
    if resolvedEntrypoints.any (·.identity == identity) then
      fail rootInstance.span "constructor helper cannot also be a callable entrypoint"
    Expansion.resolveOperation expansion {
      name := "constructor", identity, kind := identity.kind, span := rootInstance.span}
  let operations := resolvedEntrypoints ++ constructorHelper?.toList
  let exportedStates := rootInstance.exports.filter (·.kind == .state) |>.map (·.identity)
  let stateIdentities := (exportedStates ++
    operations.flatMap (·.stateIdentities) ++ constructorStateIdentities).eraseDups
  let stateIdentities := stateIdentities.mergeSort fun left right =>
    decide ((expansion.stateFieldName left).getD "" <
      (expansion.stateFieldName right).getD "")
  let mut states : List StateDecl := []
  for identity in stateIdentities do
    let some sourceMember := expansion.findMember identity
      | fail rootInstance.span "module state declaration identity is missing"
    let some kind := sourceMember.stateKind?
      | fail sourceMember.span s!"state member '{sourceMember.name}' has no declared type"
    let some fieldName := expansion.stateFieldName identity
      | fail sourceMember.span "module state declaration has no canonical field name"
    states := states ++ [{name := fieldName, kind, sealed := sourceMember.sealed, span := sourceMember.span}]
  let circuitIdentities := (operations.map (·.circuit)).eraseDups
  let circuitIdentities := circuitIdentities.mergeSort fun left right =>
    decide ((expansion.moduleMemberName left).getD "" <
      (expansion.moduleMemberName right).getD "")
  let mut circuits : List ModuleCircuitSource := []
  for identity in circuitIdentities do
    let some sourceMember := expansion.findMember identity
      | fail rootInstance.span "module circuit declaration identity is missing"
    unless identity.kind == .circuit || identity.kind == .witness do
      fail sourceMember.span "module entrypoint circuit has an invalid member kind"
    let some source := expansion.sourceExport identity
      | fail sourceMember.span s!"module circuit '{sourceMember.name}' has no source export"
    let some outputName := expansion.moduleMemberName identity
      | fail sourceMember.span "module circuit has no canonical generated name"
    circuits := circuits ++ [{identity, outputName, source, kind := identity.kind}]
  pure {root, state := states, entrypoints := resolvedEntrypoints, circuits, constructor?, constructorHelper?}

/-- Attach freshly compiled circuits to a checked module contract plan. -/
def ModuleContractPlan.assembleContract (plan : ModuleContractPlan) (name : String)
    (circuits : List Circuit) : Except Diagnostic Contract := do
  if plan.constructorHelper?.isSome then fail {} "unspecialized constructor helper"
  unless uniqueStrings (circuits.map (·.name)) do
    fail {} "duplicate compiled circuit name in module contract"
  let mut entrypoints : List Entrypoint := []
  for template in plan.entrypoints do
    unless template.stateInputChecks.isEmpty do
      fail template.span "module state inputs must be checked against the specialized source"
    let some source := plan.circuits.find? (·.identity == template.circuit)
      | fail template.span "module contract circuit source is missing"
    let some circuit := circuits.find? (·.name == source.outputName)
      | fail template.span s!"compiled module circuit '{source.outputName}' is missing"
    entrypoints := entrypoints ++ [{
      name := template.name
      circuit
      effects := template.effects
      effectGuards := template.effectGuards
      returns := template.returns
      returnViews := template.returnViews
      callInputs := template.callInputs
      callInputViews := template.callInputViews
      span := template.span
      effectSpans := template.effectSpans}]
  let ctor := some (plan.constructor?.getD {})
  pure {name, state := plan.state, constructor := ctor, entrypoints}

end Noctium.Modules
