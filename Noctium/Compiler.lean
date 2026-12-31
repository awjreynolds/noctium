import Noctium.Frontend
import Noctium.Compile

namespace Noctium.Compiler
open Lean Elab Command

open Compile (Resolved Source SourceCircuit SourceContract SourceEntry SourceWitness shippedRewrites)

private def sourceSite? (span : SourceSpan) : CommandElabM (Option Syntax) := do
  let lines ← getFileMap
  unless span.file == (← getFileName) && 0 < span.column do return none
  let start := lines.ofPosition ⟨span.line, span.column - 1⟩
  let stop := lines.ofPosition ⟨span.line + 1, 0⟩
  unless start < stop do return none
  return some (Syntax.ofRange ⟨start, stop⟩)

private def refusalSite (refusal : Compile.Refusal) : CommandElabM Syntax := do
  let site? ← match refusal with
    | .located diagnostic => sourceSite? diagnostic.span
    | .plain _ => pure none
  return site?.getD (← getRef)

private def accepted : Except Compile.Refusal α → CommandElabM α
  | .ok value => pure value
  | .error refusal => do throwErrorAt (← refusalSite refusal) refusal.text

/-- Rebuild module roots from their registered source constants for each
compiler inspection. Generated declarations remain convenient names for users,
but their cached values do not authorize compilation. -/
private unsafe def rebuildModuleOutputs : CommandElabM (Array (Name × ModuleBuildOutput)) := do
  let env ← getEnv
  let mut outputs := #[]
  for info in moduleBuildRegistry.getState env do
    unless env.isImportedConst info.contractName do
      outputs := outputs.push (info.contractName, ← rebuildModuleBuild info)
  return outputs

private def moduleCircuitFor (outputs : Array (Name × ModuleBuildOutput)) (name : Name) :
    Option ModuleCircuitBuildInfo :=
  outputs.toList.flatMap (·.2.circuits) |>.find? (·.declarationName == name)

private def importedModuleCircuit (env : Environment) (name : Name) : _root_.Bool :=
  match name with
  | .str (.str owner "__moduleCircuit") _ =>
    (moduleBuildRegistry.getState env).any fun info =>
      env.isImportedConst info.contractName && owner == info.contractName
  | _ => _root_.Bool.false

private def importedWitnessCircuit (env : Environment) (name : Name) : _root_.Bool :=
  (witnessRegistry.getState env).any (·.declaration == name)

private def moduleWitnessProgramFor (outputs : Array (Name × ModuleBuildOutput))
    (info : WitnessInfo) : Option Helpers.Program := do
  let circuit ← outputs.toList.flatMap (·.2.circuits) |>.find? fun item =>
    item.source.kind == .witness && item.programName == info.sourceName &&
      item.source.outputName == info.exportName
  pure circuit.program

private def nominalProgram (info : CircuitInfo) (program : Helpers.Program) : Helpers.Program :=
  let fieldCells := info.stateNominalFieldCells.map fun (storage, nominal) => (storage, nominal.name)
  let program := program.withNominalUIntState info.stateNominalUIntCells info.stateNominalUIntMaps
  let program := program.withNominalFieldState fieldCells
  let program := program.withNominalFieldMapKeys info.stateNominalFieldMapKeys
  program.withNominalFieldMapValues info.stateNominalFieldMapValues

private unsafe def sourceWitness (moduleOutputs : Array (Name × ModuleBuildOutput))
    (info : WitnessInfo) : CommandElabM SourceWitness := do
  let program ← match moduleWitnessProgramFor moduleOutputs info with
    | some fresh => pure fresh
    | none => Evaluation.evalComplete Helpers.Program ``Helpers.Program info.sourceName
  let {circuitName, declaration, exportName, outputName, observationArtifact?, ..} := info
  return {circuit := circuitName, declaration, program, exportName, outputName
          observation? := observationArtifact?}

private unsafe def sourceContract (moduleOutputs : Array (Name × ModuleBuildOutput))
    (name : Name) : CommandElabM SourceContract := do
  let env ← getEnv
  let contract ← match moduleOutputs.toList.find? (·.1 == name) with
    | some (_, rebuilt) => pure rebuilt.contract
    | none => Evaluation.evalComplete Contract ``Contract name
  let mut entries : List SourceEntry := []
  for stored in contract.entrypoints do
    if let some info := (circuitRegistry.getState env).find? fun info =>
        info.declName.toString == stored.circuit.name && info.stateProgram?.isSome then
      if let some (sourceName, exportName) := info.stateProgram? then
        let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
        entries := entries ++ [{circuit := stored.circuit.name, exportName,
                                program := nominalProgram info program}]
  let witnessInfo? := do
    let stored ← (← contract.constructor).witness
    (witnessRegistry.getState env).find? fun (info : WitnessInfo) =>
      info.declaration.toString == stored.circuit
  let constructorWitness? ← witnessInfo?.mapM (sourceWitness moduleOutputs)
  let circuits := contract.entrypoints.map fun stored =>
    (stored.circuit.name, circuitDeclaration env name stored.circuit.name)
  return {name, contract, entries, constructorWitness?, circuits}

private unsafe def sourceCircuits (moduleOutputs : Array (Name × ModuleBuildOutput))
    (contracts : Array SourceContract) : CommandElabM (Array SourceCircuit) := do
  let env ← getEnv
  let referenced := contracts.toList.flatMap (·.contract.entrypoints.map (·.circuit.name))
  let mut circuits := #[]
  for info in circuitRegistry.getState env do
    let name := info.declName
    let imported := env.isImportedConst name
    if !imported || (referenced.contains name.toString && info.stateProgram?.isNone &&
        !importedWitnessCircuit env name && !importedModuleCircuit env name) then
      let moduleCircuit := moduleCircuitFor moduleOutputs name
      let program? ← if moduleCircuit.isSome then pure none else
        info.sourceProgram?.mapM fun (sourceName, exportName) => do
          let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
          return (program, exportName)
      let value ← if info.stateProgram?.isSome then pure .contractEntry
        else match moduleCircuit with
          | some fresh => pure (.evaluated fresh.circuit)
          | none => pure (.evaluated (← Evaluation.evalComplete Circuit ``Circuit name))
      let fresh? := moduleCircuit.map fun fresh => (toJson fresh.signatureArtifact).pretty
      circuits := circuits.push
        {name, value, imported, program?, specialization? := fresh? <|> info.specializationArtifact?
         inputViews := info.aggregateInputs}
  return circuits

private unsafe def evaluatedSource (moduleOutputs : Array (Name × ModuleBuildOutput))
    (typescript : _root_.Bool := Bool.false) :
    CommandElabM Source := do
  if (← get).messages.hasErrors then
    throwError "cannot export Noctium artifacts after source elaboration errors"
  let env ← getEnv
  let contracts ← ((contractRegistry.getState env).filter (!env.isImportedConst ·)).mapM
    (sourceContract moduleOutputs)
  let circuits ← sourceCircuits moduleOutputs contracts
  let witnesses ← ((witnessRegistry.getState env).filter (!env.isImportedConst ·.declaration)).mapM
    (sourceWitness moduleOutputs)
  let migrations ← ((migrationRegistry.getState env).filter (!env.isImportedConst ·)).mapM
    fun name => return (name, ← Evaluation.evalComplete Migration ``Migration name)
  let controls ← ((controlRegistry.getState env).filter (!env.isImportedConst ·)).mapM
    fun name => return (name, ← Evaluation.evalComplete Json ``Lean.Json name)
  let assertions := (assertionRegistry.getState env).map fun (name, operation, diagnostics) =>
    {name, operation, diagnostics}
  let mut functions := #[]
  if typescript then
    for (name, _) in sourceFunctionRegistry.getState env do
      unless env.isImportedConst name do
        let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program name
        functions := functions.push (name, program)
  return {contracts, circuits, witnesses, migrations, controls, assertions, functions}

private unsafe def inspect : CommandElabM String := do
  let moduleOutputs ← rebuildModuleOutputs
  let source ← evaluatedSource moduleOutputs
  let {circuits, contracts, migrations, ..} ← accepted (Compile.resolve source)
  let counted := s!"checked {circuits.size} circuit(s), {contracts.size} contract(s)"
  return if migrations.isEmpty then counted else s!"{counted}, {migrations.size} migration(s)"

private def declaredBy (stx : Syntax) (name : Name) : CommandElabM _root_.Bool := do
  let some ranges ← findDeclarationRanges? name | return Bool.false
  let some range := stx.getRange? | return Bool.false
  let start := (← getFileMap).ofPosition ranges.range.pos
  return range.start ≤ start && start < range.stop

private def reportDeclaration (stx : Syntax) : CommandElabM Unit := do
  unless Elab.inServer.get (← getOptions) do return
  let env ← getEnv
  let contracts ← (contractRegistry.getState env).filterM (declaredBy stx)
  let witnesses ← (witnessRegistry.getState env).filterM fun info => do
    return contracts.any (·.isPrefixOf info.sourceName) || (← declaredBy stx info.declaration)
  let mut results := #[]
  for info in witnesses do
    let source ← unsafe sourceWitness #[] info
    results := results.push ((Compile.resolveWitness source).map fun _ => ())
  for name in contracts do
    let source ← unsafe sourceContract #[] name
    results := results.push ((Compile.resolveContract source).map fun _ => ())
  for outcome in results do
    if let .error refusal := outcome then
      logErrorAt (← refusalSite refusal) refusal.text
      return

initialize addLinter {run := reportDeclaration}

elab "#noctium_check" : command => do
  let checked ← unsafe inspect
  logInfo m!"{checked}; target integration unqualified"

private def checkRequiredTarget (profile : TargetProfile) : CommandElabM Unit := do
  checkSourceApiRequirements (← getEnv)
  let required := noctium.requiredTarget.get (← getOptions)
  unless required.isEmpty do
    unless required == TargetProfile.current.name do
      throwError "unknown Noctium source target requirement '{required}', \
        expected '{TargetProfile.current.name}'"
  for requirement in sourceTargetRequirements (← getEnv) do
    unless requirement.profileName == profile.name do
      throwError "Noctium module '{requirement.moduleName}' requires target '{requirement.profileName}', selected '{profile.name}'"

private def checkTarget (profile : TargetProfile) : CommandElabM Unit := do
  checkRequiredTarget profile
  let checked ← unsafe inspect
  logInfo m!"{checked}; target {profile.name} ({profile.qualification})"

private def parseTargetProfile (source : String) : CommandElabM TargetProfile := do
  match TargetProfile.parse source with
  | .ok profile => pure profile
  | .error message => throwError "invalid target profile: {message}"

elab "#noctium_check_target" profileJson:str : command => do
  if ← hasFailedDeclaration then return
  let profile ← parseTargetProfile profileJson.getString
  checkTarget profile

/-- Reject an unsupported target before writing the selected artifacts. -/
private def compileArtifacts (directory display : String) (request : Compile.Request) :
    CommandElabM Unit := do
  checkRequiredTarget request.profile
  let source ← unsafe do evaluatedSource (← rebuildModuleOutputs) request.typescript
  let made ← accepted (Compile.compile request source)
  let root : System.FilePath := directory
  for file in made.files do
    let target := root / file.path
    liftIO <| IO.FS.createDirAll (target.parent.getD root)
    liftIO <| IO.FS.writeBinFile target file.text.toUTF8
  let relations := s!"{made.circuits} circuit relation(s)"
  let entries := s!"{made.entrypoints} native entrypoint relation(s)"
  if made.controls == 0 then
    logInfo m!"emitted {relations}, {entries}, and state metadata to {display}; not a deployable contract bundle"
  else
    logInfo m!"emitted {made.controls} host-only control plan(s), {relations}, and {entries} to {display}; structured native guards unavailable"

private def pathArgument (text setting : String) : CommandElabM String := do
  if !text.isEmpty then return text
  let some value ← IO.getEnv setting | throwError "the compile command has no output directory"
  return value

elab "#noctium_compile_target" directory:str profileJson:str displayDirectory:(str)? selection:(str)?
    bindings:(str)? extra:str* : command => do
  unless extra.isEmpty do throwError "unexpected compile argument"
  if ← hasFailedDeclaration then return
  let profile ← parseTargetProfile profileJson.getString
  let selection ← match selection with
    | none => pure []
    | some value =>
      match Json.parse value.getString >>= fromJson? >>= List.mapM ArtifactRole.parse with
      | .ok roles => pure roles
      | .error message => throwError "{message}"
  let target := (bindings.map (·.getString)).getD ""
  if !target.isEmpty && target != "rust" && target != "typescript" then throwError "unsupported binding target '{target}'"
  let rustBindings := target == "rust"
  match ArtifactRole.validateSelection selection rustBindings (target == "typescript") with
  | .ok _ =>
    let folder ← pathArgument directory.getString "NOCTIUM_COMPILE_OUTPUT"
    let display := (displayDirectory.map (·.getString)).getD folder
    let display ← if directory.getString.isEmpty then pathArgument "" "NOCTIUM_COMPILE_DISPLAY"
      else pure display
    compileArtifacts folder display {profile, roles := selection, rust := rustBindings
                                     typescript := target == "typescript"}
  | .error message => throwError "{message}"

end Noctium.Compiler
