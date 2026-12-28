import Noctium.Frontend
import Noctium.Backend.PlanJson
import Noctium.Backend.Migration
import Noctium.Backend.KeyGeneration
import Noctium.EntryPointHash
import Noctium.Target
import Noctium.ArtifactRole
import Noctium.StateLayout
import Noctium.PlanFields
import Noctium.RustBinding
import Noctium.TypeScriptBinding

namespace Noctium.Compiler
open Lean Elab Command

private def sourceCapabilities : Capabilities := Capabilities.source

private def failDiagnostic (d : Diagnostic) : CommandElabM α :=
  throwError "{d.span.file}:{d.span.line}:{d.span.column}: {d.message}"

private def requireKeyGeneration (span : SourceSpan) (relation : Json) : CommandElabM Unit := do
  if let some message := Backend.KeyGeneration.refusalReason? relation then
    failDiagnostic {span, message}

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
  (witnessRegistry.getState env).any (·.circuitName == name)

private def moduleWitnessProgramFor (outputs : Array (Name × ModuleBuildOutput))
    (info : WitnessInfo) : Option Helpers.Program := do
  let circuit ← outputs.toList.flatMap (·.2.circuits) |>.find? fun item =>
    item.source.kind == .witness && item.programName == info.sourceName &&
      item.source.outputName == info.exportName
  pure circuit.program

/-- Evaluate only definitions generated and registered by the Noctium elaborators. -/
private unsafe def registeredCircuits (moduleOutputs : Array (Name × ModuleBuildOutput))
    (contracts : Array (Name × Contract)) :
    CommandElabM (Array (Name × Circuit)) := do
  let env ← getEnv
  let referencedCircuits := contracts.toList.flatMap fun (_, contract) =>
    contract.entrypoints.map (·.circuit.name)
  let mut circuits := #[]
  for info in circuitRegistry.getState env do
    let imported := env.isImportedConst info.declName
    let selectedImportedOrdinary := imported &&
      referencedCircuits.contains info.declName.toString &&
      info.stateProgram?.isNone &&
      !importedWitnessCircuit env info.declName &&
      !importedModuleCircuit env info.declName
    if !imported || selectedImportedOrdinary then
      let moduleCircuit := moduleCircuitFor moduleOutputs info.declName
      if moduleCircuit.isNone then
        if let some (sourceName, exportName) := info.sourceProgram? then
          let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
          match ComponentDisclosure.checkProgram program exportName with
          | .ok _ => pure ()
          | .error d => failDiagnostic d
      if let some text := info.specializationArtifact? then
        match Helpers.Specialization.parseSignatureArtifactText text with
        | .ok _ => pure ()
        | .error message => throwError "invalid generic specialization signature artifact: {message}"
      let circuit ← if info.stateProgram?.isSome then
          let some compiledEntry := contracts.toList.flatMap (·.2.entrypoints) |>.find?
            (·.circuit.name == info.declName.toString)
            | throwError "structured ledger circuit has no owning contract: {info.declName}"
          pure compiledEntry.circuit
        else match moduleCircuit with
          | some fresh => pure fresh.circuit
          | none => Evaluation.evalComplete Circuit ``Circuit info.declName
      match circuit.validate sourceCapabilities with
      | .error d => failDiagnostic d
      | .ok _ =>
        if selectedImportedOrdinary then
          unless circuit.name == info.declName.toString do
            throwError "registered circuit identity does not match declaration '{info.declName}'"
        match Disclosure.circuit circuit with
        | .error d => failDiagnostic d
        | .ok _ => circuits := circuits.push (info.declName, circuit)
  return circuits

private unsafe def registeredContracts (moduleOutputs : Array (Name × ModuleBuildOutput))
    (rewrites : Backend.Zkir.Rewrites) :
    CommandElabM (Array (Name × Contract) × Array (Name × String × Witness.Compiled)) := do
  let env ← getEnv
  let mut contracts : Array (Name × Contract) := #[]
  let mut hosted : Array (Name × String × Witness.Compiled) := #[]
  for name in contractRegistry.getState env do
    unless env.isImportedConst name do
      let contract ← match moduleOutputs.toList.find? (·.1 == name) with
        | some (_, rebuilt) => pure rebuilt.contract
        | none => Evaluation.evalComplete Contract ``Contract name
      let mut entries : List Entrypoint := []
      for compiledEntry in contract.entrypoints do
        let source := (circuitRegistry.getState env).find? fun info =>
          info.declName.toString == compiledEntry.circuit.name && info.stateProgram?.isSome
        let rebuilt : Entrypoint × Option Witness.Compiled ← match source with
          | some {stateProgram? := some (sourceName, exportName), stateNominalUIntCells, stateNominalFieldCells, stateNominalUIntMaps, stateNominalFieldMapKeys, stateNominalFieldMapValues, ..} => do
            let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
            let program := program.withNominalUIntState stateNominalUIntCells stateNominalUIntMaps
            let nominalFieldCells := stateNominalFieldCells.map fun (storage, nominal) =>
              (storage, nominal.name)
            let program := program.withNominalFieldState nominalFieldCells
            let program := program.withNominalFieldMapKeys stateNominalFieldMapKeys
            let program := program.withNominalFieldMapValues stateNominalFieldMapValues
            let (fresh, hostWitness) ← match Witness.compileStateEntrypointWithWitness program exportName
                contract.state compiledEntry.circuit.name rewrites with
              | .ok value => pure value
              | .error d => failDiagnostic d
            let namedCircuit := {fresh.circuit with name := compiledEntry.circuit.name}
            pure ({fresh with name := compiledEntry.name, circuit := namedCircuit}, hostWitness)
          | _ => pure (compiledEntry, none)
        let (rebuiltEntry, hostWitness) := rebuilt
        if let some compiled := hostWitness then
          hosted := hosted.push (name, rebuiltEntry.name, compiled)
        entries := entries ++ [rebuiltEntry]
      let contract := {contract with entrypoints := entries}
      match contract.validate sourceCapabilities with
      | .error d => failDiagnostic d
      | .ok _ =>
        match Disclosure.contract contract with
        | .error d => failDiagnostic d
        | .ok _ => contracts := contracts.push (name, contract)
  return (contracts, hosted)

private def validateArtifactStem (text : String) : CommandElabM Unit := do
  if text.contains '/' || text.contains '\\' || (text.splitOn "..").length > 1 then
    throwError "declaration name is not a safe artifact filename: {text}"

private def validateArtifactName (name : Name) : CommandElabM Unit :=
  validateArtifactStem (artifactName name)

private def migrationUnit (migration : Migration) : Contract where
  name := migration.name
  state := migration.nextState
  entrypoints := [migration.entrypoint]
  span := migration.span

private unsafe def inspectWithModules (moduleOutputs : Array (Name × ModuleBuildOutput))
    (rewrites : Backend.Zkir.Rewrites := .disabled) :
    CommandElabM (Array (Name × Circuit) × Array (Name × Contract) × Array (Name × Migration) ×
      Array (Name × String × Witness.Compiled)) := do
  if (← get).messages.hasErrors then
    throwError "cannot export Noctium artifacts after source elaboration errors"
  let (contracts, hosted) ← registeredContracts moduleOutputs rewrites
  let circuits ← registeredCircuits moduleOutputs contracts
  let sourceEnv ← getEnv
  let controls := (controlRegistry.getState sourceEnv).filter (!sourceEnv.isImportedConst ·)
  let mut migrations := #[]
  for name in migrationRegistry.getState sourceEnv do
    unless sourceEnv.isImportedConst name do
      let migration ← Evaluation.evalComplete Migration ``Migration name
      match migration.validate sourceCapabilities with
      | .error diagnostic => failDiagnostic diagnostic
      | .ok _ => migrations := migrations.push (name, migration)
  if circuits.isEmpty && controls.isEmpty && migrations.isEmpty then
    throwError "source contains no Noctium circuit declarations"
  for (name, _) in migrations do validateArtifactName name
  for name in controls do validateArtifactName name
  for (name, _) in circuits do validateArtifactName name
  for (name, contract) in contracts do
    validateArtifactName name
    for ep in contract.entrypoints do
      validateArtifactStem ep.name
      unless circuits.any (fun (_, circuit) => circuit.name == ep.circuit.name) do
        throwError "contract entrypoint references imported circuit '{ep.circuit.name}'; include its source declaration in this compilation unit"
  return (circuits, contracts, migrations, hosted)

private unsafe def inspect : CommandElabM String := do
  let moduleOutputs ← rebuildModuleOutputs
  let (circuits, contracts, migrations, _) ← inspectWithModules moduleOutputs
  let counted := s!"checked {circuits.size} circuit(s), {contracts.size} contract(s)"
  return if migrations.isEmpty then counted else s!"{counted}, {migrations.size} migration(s)"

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

private unsafe def checkTarget (profile : TargetProfile) : CommandElabM Unit := do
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
  unsafe checkTarget profile

/-- Reject an unsupported target before writing the selected artifacts. -/
private def compileArtifacts (directory : String) (profile : TargetProfile)
    (displayDirectory : String := directory) (roles : List ArtifactRole := [])
    (rustBindings typescriptBindings : _root_.Bool := Bool.false) : CommandElabM Unit := do
  checkRequiredTarget profile
  let rewrites : Backend.Zkir.Rewrites := .rangeAndAssertions
  let moduleOutputs ← unsafe rebuildModuleOutputs
  let (circuits, contracts, migrations, hosted) ← unsafe inspectWithModules moduleOutputs rewrites
  if typescriptBindings && !migrations.isEmpty then
    throwError "a migration has no TypeScript binding; the layout migration host runs it"
  let migrationNamed := fun name => (migrations.find? (·.1 == name)).map (·.2)
  let contracts := contracts ++ migrations.map fun (name, step) => (name, migrationUnit step)
  let emit := fun role => roles.isEmpty || roles.contains role
  let contracts := if emit .ledger then contracts else #[]
  let entryCircuits := contracts.toList.flatMap fun (_, contract) => contract.entrypoints.map (·.circuit.name)
  -- Lower and validate the requested products before publishing files.
  let mut lowered : Array (ArtifactRole × String × String) := #[]
  let sourceEnv ← getEnv
  let circuitInfos := circuitRegistry.getState sourceEnv
  let controls := if emit .control then
    (controlRegistry.getState sourceEnv).filter (!sourceEnv.isImportedConst ·) else #[]
  let witnesses := (witnessRegistry.getState sourceEnv).filter (!sourceEnv.isImportedConst ·.circuitName)
  let mut witnessMetadata : Array Json := #[]
  let mut standaloneWitnesses : Array (String × Witness.Compiled) := #[]
  for name in controls do
    validateArtifactName name
    let plan ← unsafe Evaluation.evalComplete Json ``Lean.Json name
    lowered := lowered.push (.control, artifactName name ++ ".control.json", plan.pretty)
  for (name, circuit) in (if emit .standalone then circuits else #[]) do
    match Backend.Zkir.lowerCircuit circuit rewrites with
    | .error d => failDiagnostic d
    | .ok json =>
      requireKeyGeneration circuit.span json
      lowered := lowered.push (.standalone, artifactName name ++ ".zkir", json.pretty)
  for (name, _) in (if emit .specialization then circuits else #[]) do
    let some info := circuitRegistry.getState (← getEnv) |>.find? (·.declName == name)
      | throwError "missing circuit registry entry for '{name}'"
    if let some fresh := moduleCircuitFor moduleOutputs name then
      lowered := lowered.push (.specialization, artifactName name ++ ".specialization.json",
        (Lean.toJson fresh.signatureArtifact).pretty)
    else if let some text := info.specializationArtifact? then
      let artifact ← match Helpers.Specialization.parseSignatureArtifactText text with
        | .ok artifact => pure artifact
        | .error message => throwError "invalid generic specialization signature artifact: {message}"
      lowered := lowered.push (.specialization, artifactName name ++ ".specialization.json", (Lean.toJson artifact).pretty)
  for info in witnesses do
    let witnessPrefix := artifactName info.circuitName
    if emit .witness && (emit .standalone || entryCircuits.contains info.circuitName.toString) then
      let moduleProgram := moduleWitnessProgramFor moduleOutputs info
      -- Ledger-only bindings replace the standalone relation with the checked ledger relation.
      let cached := if moduleProgram.isNone && !(rewrites != .disabled && emit .standalone) then
        (checkedWitnesses.getState sourceEnv).find? info.circuitName
        else none
      let compiled ← match cached with
        | some value => pure value
        | none => do
          let program ← match moduleProgram with
            | some fresh => pure fresh
            | none =>
              unsafe Evaluation.evalComplete Helpers.Program ``Helpers.Program info.sourceName
          match Witness.compile program info.exportName info.circuitName.toString info.outputName rewrites with
          | .ok value => pure value
          | .error diagnostic => failDiagnostic diagnostic
      standaloneWitnesses := standaloneWitnesses.push (info.circuitName.toString, compiled)
      if emit .standalone then
        lowered := lowered.push (.witness, witnessPrefix ++ ".witness.json", compiled.binding.compress)
        lowered := lowered.push (.witness, witnessPrefix ++ ".witness.control.json", compiled.plan.pretty)
        witnessMetadata := witnessMetadata.push (Json.mkObj [("circuit", toJson info.circuitName.toString),
          ("bindingFile", toJson (witnessPrefix ++ ".witness.json")), ("controlFile", toJson (witnessPrefix ++ ".witness.control.json")),
          ("target", toJson ("standalone" : String)), ("nativeWitnessQualified", toJson Bool.false)])
    if emit .observations then
      if let some text := info.observationArtifact? then
        let observation ← match Json.parse text with
          | .ok value => pure value
          | .error message => throwError "invalid source observation artifact: {message}"
        lowered := lowered.push (.observations, witnessPrefix ++ ".observations.json", observation.pretty)
  for (name, contract) in contracts do
    for ep in contract.entrypoints do
      let ep := Passes.pruneEntrypoint ep
      if !(emit .witness) && witnesses.any (·.circuitName.toString == ep.circuit.name) then
        throwError "ledger entrypoint '{name}.{ep.name}' requires --emit witness"
      let (plan, json) ← if let some migration := migrationNamed name then
        match migration.lower rewrites with
        | .error diagnostic => failDiagnostic diagnostic
        | .ok artifacts => pure artifacts
      else
        match Backend.Zkir.lowerPrunedEntrypoint contract.state ep rewrites with
        | .error d => failDiagnostic d
        | .ok artifacts => pure artifacts
      requireKeyGeneration ep.circuit.span json
      lowered := lowered.push (.ledger, nativeCircuitFile name ep, json.pretty)
      let compiledWitness? ← if let some (_, compiled) :=
          standaloneWitnesses.find? (fun (circuitName, _) => circuitName == ep.circuit.name) then
          pure (some compiled)
        else if let some (_, _, compiled) := hosted.find? (fun (owner, entrypoint, _) =>
            owner == name && entrypoint == ep.name) then do
          unless emit .witness do
            throwError "ledger entrypoint '{name}.{ep.name}' requires --emit witness"
          pure (some compiled)
        else pure none
      if let some compiled := compiledWitness? then
        let compiled ← match Witness.bindEntrypoint compiled json name.toString ep.name
            (nativeCircuitFile name ep) profile.name
            ((plan.reads.drop (Backend.Impact.publicInputReadCount ep.circuit.inputs)).flatMap (·.bindings))
            ep.callInputs with
          | .ok value => pure value
          | .error diagnostic => failDiagnostic diagnostic
        let witnessPrefix := artifactName name ++ "." ++ ep.name
        lowered := lowered.push (.witness, witnessPrefix ++ ".witness.json", compiled.binding.compress)
        lowered := lowered.push (.witness, witnessPrefix ++ ".witness.control.json", compiled.plan.pretty)
        if rustBindings then
          let code ← match RustBinding.generate (witnessPrefix ++ ".witness.control.json") compiled.binding with
            | .ok value => pure value
            | .error message => throwError "invalid Rust witness interface: {message}"
          lowered := lowered.push (.rustBinding, "bindings/rust/" ++ witnessPrefix ++ ".rs", code)
        witnessMetadata := witnessMetadata.push (Json.mkObj [("circuit", toJson ep.circuit.name),
          ("bindingFile", toJson (witnessPrefix ++ ".witness.json")), ("controlFile", toJson (witnessPrefix ++ ".witness.control.json")),
          ("target", toJson ("entrypoint" : String)), ("contract", toJson name.toString),
          ("entrypoint", toJson ep.name), ("nativeWitnessQualified", toJson Bool.false)])
      let info := circuitInfos.find? fun info =>
        info.declName.toString == ep.circuit.name && info.witnessCallArguments?.isNone
      let inputViews := (info.map CircuitInfo.aggregateInputs).getD []
      let planJson ← match nativePlanJsonChecked profile name contract.state contract.constructor ep plan
          (emit .standalone) inputViews with
        | .ok value => pure value
        | .error message => throwError "invalid native plan metadata: {message}"
      let planJson := match migrationNamed name with
        | some migration => withPriorState migration planJson
        | none => planJson
      unless PlanFields.listed planJson do
        throwError "the plan of {name}.{ep.name} has other fields than Noctium.PlanFields lists. \
          Proof readers that call currentPlan accept a new field of PlanFields.always unseen, so \
          decide in each of them what the field means"
      if typescriptBindings then
        let code ← match TypeScriptBinding.generate profile.name planJson (compiledWitness?.map (·.plan)) with
          | .ok value => pure value
          | .error message => throwError "invalid TypeScript interface for {name}.{ep.name}: {message}"
        let moduleFile := "bindings/typescript/" ++ artifactName name ++ "." ++ ep.name ++ ".ts"
        lowered := lowered.push (.typescriptBinding, moduleFile, code)
      let file := nativePlanFile name ep
      let content := if emit .standalone then planJson.pretty else planJson.compress
      lowered := lowered.push (.ledger, file, content)
  if lowered.isEmpty then throwError "source has no artifacts for the selected roles"
  if typescriptBindings && !(lowered.any (·.1 == .typescriptBinding)) then
    throwError "--bindings typescript requires a ledger entrypoint"
  if rustBindings && !(lowered.any (·.1 == .rustBinding)) then
    throwError "--bindings rust requires a ledger entrypoint with a host witness"
  let ordered := lowered.toList.mergeSort fun left right =>
    if left.2.1 == right.2.1 then decide (left.1.label < right.1.label)
    else if left.2.1.toLower == right.2.1.toLower then decide (left.2.1 < right.2.1)
    else decide (left.2.1.toLower < right.2.1.toLower)
  let mut previous : Option (String × ArtifactRole) := none
  for (role, file, _) in ordered do
    if let some (previousFile, previousRole) := previous then
      if previousFile == file then
        throwError "generated artifact filenames collide: '{file}' ({previousRole.label} and {role.label}); rename the circuit or contract entrypoint"
      if previousFile.toLower == file.toLower then
        throwError "generated artifact filenames differ only in letter case: '{previousFile}' and '{file}'; rename the circuit or contract entrypoint"
    previous := some (file, role)
  let fileText := fun (content : String) => content ++ "\n"
  let fileDigest? := fun (file : String) =>
    (lowered.find? (·.2.1 == file)).map fun (_, _, content) =>
      EntryPointHash.sha256Hex (fileText content).toUTF8
  let assertions := assertionRegistry.getState (← getEnv)
  let diagnostics := fun (name : Name) (operation : Option String) =>
    match assertions.find? (fun row => row.1 == name && row.2.1 == operation) with
    | none => []
    | some (_, _, rows) => rows
  let diagnosticFields := fun (rows : List Json) =>
    if rows.isEmpty then [] else [("assertionDiagnostics", toJson rows)]
  let contractMetadata ← contracts.mapM fun (name, contract) => do
    let entrypoints ← contract.entrypoints.mapM fun ep => do
      let baseFields : List (String × Json) := [
        ("name", toJson ep.name), ("circuit", toJson ep.circuit.name),
        ("nativeCircuitFile", toJson (nativeCircuitFile name ep)),
        ("nativePlanFile", toJson (nativePlanFile name ep)),
        ("nativeCircuitQualified", toJson Bool.false),
        ("effects", toJson (ep.effects.zipIdx.map fun (effect, index) =>
          guardedEffectJson (ep.effectGuards[index]?.getD none) effect))]
      let callInputFields : List (String × Json) := if ep.callInputs.isEmpty then [] else [
        ("callInputs", toJson ep.callInputs)]
      let callInputViewFields := if ep.callInputViews.isEmpty then [] else [
        ("callInputViews", inputViewsJson ep.callInputViews)]
      let returnFields : List (String × Json) := if ep.returns.isEmpty then [] else [
        ("returns", toJson (ep.returns.map fun returned => Json.mkObj [
          ("name", toJson returned.name), ("type", toJson (NativeExpression.typeName returned.ty)),
          ("visibility", toJson ("public" : String)),
          ("expression", NativeExpression.toJson returned.value)]))]
      let returnViews ← ofExcept (returnViewsJsonChecked ep.returnViews)
      let returnViewFields : List (String × Json) := if ep.returnViews.isEmpty then [] else [
        ("returnViews", returnViews)]
      let some planDigest := fileDigest? (nativePlanFile name ep)
        | throwError "no digest for the plan of entrypoint '{ep.name}'"
      let some circuitDigest := fileDigest? (nativeCircuitFile name ep)
        | throwError "no digest for the circuit of entrypoint '{ep.name}'"
      let digestFields : List (String × Json) := [
        ("nativePlanSha256", toJson planDigest), ("nativeCircuitSha256", toJson circuitDigest)]
      let checks := diagnostics ep.circuit.name.toName none ++ diagnostics name (some ep.name)
      pure (Json.mkObj (baseFields ++ diagnosticFields checks ++ digestFields ++ callInputFields ++
        callInputViewFields ++ returnFields ++ returnViewFields))
    let constructorFields ← match contract.constructor with
      | none => pure []
      | some ctor => do
        let encoded ← match constructorJsonChecked ctor with
          | .ok value => pure value
          | .error message => throwError "invalid constructor metadata: {message}"
        pure [("constructor", encoded)]
    let state ← ofExcept (contract.state.mapM stateJsonChecked)
    let priorFields ← match migrationNamed name with
      | none => pure []
      | some migration => do
        pure [("priorState", toJson (← ofExcept (migration.priorState.mapM stateJsonChecked)))]
    pure (Json.mkObj ([
      ("name", toJson name.toString),
      ("state", toJson state),
      ("entrypoints", toJson entrypoints)] ++ constructorFields ++ priorFields))
  let controlFields := if controls.isEmpty then [] else [
    ("hostControlPlans", toJson (controls.toList.map fun name => Json.mkObj [
      ("name", toJson name.toString), ("file", toJson (artifactName name ++ ".control.json")),
      ("nativeGuardQualified", toJson Bool.false)]))]
  let witnessFields := if witnessMetadata.isEmpty then [] else [("hostWitnessPlans", Json.arr witnessMetadata)]
  let selectedRoles := ArtifactRole.selectable.filter emit ++
    (if rustBindings then [.rustBinding] else []) ++
    (if typescriptBindings then [.typescriptBinding] else [])
  let inventory := [("artifacts", Json.arr (lowered.map fun (role, file, content) =>
    Json.mkObj ([("role", toJson role.label), ("file", toJson file)] ++
      if role == .typescriptBinding then
        [("abiVersion", toJson (1 : Nat)), ("sha256", toJson (EntryPointHash.sha256Hex (content ++ "\n").toUTF8))]
      else if role == .rustBinding then
        [("sha256", toJson (EntryPointHash.sha256Hex (content ++ "\n").toUTF8))]
      else [])))]
  let circuitSchemas := (if emit .standalone then circuits else #[]).map fun (name, circuit) =>
    let info := circuitInfos.find? (fun (info : CircuitInfo) => info.declName == name)
    let views := (info.map CircuitInfo.aggregateInputs).getD []
    let schema := circuitSchemaJson name circuit (inputViews := views)
    (diagnosticFields (diagnostics name none)).foldl (fun (json : Json) (key, value) => json.setObjVal! key value) schema
  let metadata := Json.mkObj ([
    ("schemaVersion", toJson (4 : Nat)),
    ("stateLayout", StateLayout.json),
    ("roles", toJson (selectedRoles.map ArtifactRole.label)), ("target", toJson profile.name),
    ("targetProfile", toJson profile),
    ("qualification", toJson ("unqualified-relation-and-state-description" : String)),
    ("deployable", toJson Bool.false),
    ("contracts", Json.arr contractMetadata),
    ("circuits", toJson circuitSchemas)] ++
    controlFields ++ witnessFields ++ inventory)
  let path : System.FilePath := directory
  liftIO <| IO.FS.createDirAll path
  if typescriptBindings then liftIO <| IO.FS.createDirAll (path / "bindings" / "typescript")
  if rustBindings then liftIO <| IO.FS.createDirAll (path / "bindings" / "rust")
  for (_, name, content) in lowered do
    liftIO <| IO.FS.writeFile (path / name) (fileText content)
  liftIO <| IO.FS.writeFile (path / "noctium.json") (metadata.pretty ++ "\n")
  let nativeCount : Nat := contracts.foldl (fun total (_, contract) => total + contract.entrypoints.length) 0
  let standaloneCount := if emit .standalone then circuits.size else 0
  if controls.isEmpty then
    logInfo m!"emitted {standaloneCount} circuit relation(s), {nativeCount} native entrypoint relation(s), and state metadata to {displayDirectory}; not a deployable contract bundle"
  else
    logInfo m!"emitted {controls.size} host-only control plan(s), {standaloneCount} circuit relation(s), and {nativeCount} native entrypoint relation(s) to {displayDirectory}; structured native guards unavailable"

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
    let display := (displayDirectory.map (·.getString)).getD directory.getString
    compileArtifacts directory.getString profile display selection rustBindings (target == "typescript")
  | .error message => throwError "{message}"

end Noctium.Compiler
