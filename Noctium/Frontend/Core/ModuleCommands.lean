import Noctium.Frontend.Core.Circuits

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

private def moduleProgramDeclName (contractName : Name) (ordinal : Nat) : Name :=
  contractName ++ Name.str .anonymous ("__moduleProgram_" ++ toString ordinal)

def moduleCircuitDeclName (contractName : Name) (outputName : String) : Name :=
  contractName ++ Name.str .anonymous "__moduleCircuit" ++ Name.str .anonymous outputName

def circuitDeclaration (env : Environment) (contract : Name) (circuit : String) : String :=
  let own := moduleCircuitDeclName contract circuit
  if (circuitRegistry.getState env).any (·.declName == own) then own.toString else circuit

private def moduleCapabilities : Capabilities := {
  typedBoolean := Bool.true
  poseidon2 := Bool.true
  persistentHash32 := Bool.true
  persistentHashVector32 := Bool.true
  persistentHashNative := Bool.true
  sha512 := Bool.true
  keccak256 := Bool.true
  bytes32Conversions := Bool.true
  hashToCurve := Bool.true
  jubjub := Bool.true
  foreignValues := Bool.true
  foreignArithmetic := Bool.true
  foreignByteConversions := Bool.true
  stateMaps := Bool.true}

/-- Re-read every registered module definition constant before expansion. -/
unsafe def moduleRegistryForBuild : CommandElabM Modules.Registry := do
  let mut registry : Modules.Registry := {}
  for info in moduleSourceRegistry.getState (← getEnv) do
    let definition ←
      Evaluation.evalComplete Modules.Definition ``Modules.Definition info.definitionName
    registry ← match registry.register info.sourceName definition with
      | .ok value => pure value
      | .error diagnostic => failDisclosure diagnostic *> throwError "module registration failed"
  pure registry

/-- Re-expand a registered module root from exact source constants. This is
called by both elaboration and the compiler's mandatory source checks. -/
unsafe def rebuildModuleBuild (buildInfo : ModuleBuildInfo) : CommandElabM ModuleBuildOutput := do
  let registry ← moduleRegistryForBuild
  let request ← Evaluation.evalComplete Modules.Request ``Modules.Request buildInfo.requestName
  let expansion ← match Modules.expand registry request.sourceName request.arguments with
    | .ok value => pure value
    | .error diagnostic => failDisclosure diagnostic *> throwError "module expansion failed"
  let plan ← match expansion.contractPlan expansion.root request.constructorInputs request.constructorHelper? with
    | .ok value => pure value
    | .error diagnostic => failDisclosure diagnostic *> throwError "module contract planning failed"
  let groups ← match plan.specializationGroups with
    | .ok value => pure value
    | .error diagnostic => failDisclosure diagnostic *> throwError "module specialization planning failed"
  let mut sources : List (Name × Helpers.Specialization.Program) := []
  for group in groups do
    let source ← Evaluation.evalComplete Helpers.Specialization.Program
      ``Helpers.Specialization.Program group.sourceProgram
    sources := sources ++ [(group.sourceProgram, source)]
  let specialized ← match plan.specializeWithSources {} sources with
    | .ok value => pure value
    | .error diagnostic => failDisclosure diagnostic *> throwError "module helper specialization failed"
  let mut programs : List (Name × Name × Helpers.Program) := []
  let mut ordinal := 0
  for (sourceName, batch) in specialized.batches do
    let programName := moduleProgramDeclName buildInfo.contractName ordinal
    programs := programs ++ [(sourceName, programName, batch.program)]
    ordinal := ordinal + 1
  let mut circuitInfos : List ModuleCircuitBuildInfo := []
  let mut circuitValues : List Circuit := []
  for source in plan.circuits do
    let some (_, programName, program) := programs.find? (·.1 == source.source.program)
      | throwError "module source program was not specialized"
    match ComponentDisclosure.checkProgram program source.outputName with
    | .ok _ => pure ()
    | .error diagnostic => failDisclosure diagnostic
    let circuit ← match source.kind with
      | .witness => do
        match Witness.prepare program source.outputName source.outputName with
        | .ok prepared => pure prepared.circuit
        | .error diagnostic => failDisclosure diagnostic *> throwError "module witness compilation failed"
      | .circuit =>
        match Helpers.compile program source.outputName with
        | .ok compiled => pure compiled
        | .error diagnostic => failDisclosure diagnostic *> throwError "module circuit compilation failed"
      | _ => throwError "module circuit plan contains a non-circuit member"
    match Disclosure.circuit circuit with
    | .ok _ => pure ()
    | .error diagnostic => failDisclosure diagnostic
    let some (_, batch) := specialized.batches.find? (·.1 == source.source.program)
      | throwError "module specialization batch was not retained"
    let some signatureArtifact := batch.signatureArtifactFor source.outputName
      | throwError "module specialization signature is missing"
    let declarationName := moduleCircuitDeclName buildInfo.contractName source.outputName
    circuitInfos := circuitInfos ++ [{
      source
      declarationName
      programName
      program
      circuit
      signatureArtifact}]
    circuitValues := circuitValues ++ [circuit]
  let contract ← match specialized.plan.assembleContract buildInfo.contractName.toString circuitValues with
    | .ok value => pure value
    | .error diagnostic => failDisclosure diagnostic *> throwError "module contract assembly failed"
  match contract.validate moduleCapabilities with
  | .ok _ => pure ()
  | .error diagnostic => failDisclosure diagnostic
  match Disclosure.contract contract with
  | .ok _ => pure ()
  | .error diagnostic => failDisclosure diagnostic
  pure {specialized, contract, programs, circuits := circuitInfos}

private partial def nameTerm : Name → CommandElabM (TSyntax `term)
  | .anonymous => `(Lean.Name.anonymous)
  | .str parent component => do
    let parentTerm ← nameTerm parent
    `(Lean.Name.str $parentTerm $(stringTerm component))
  | .num parent value => do
    let parentTerm ← nameTerm parent
    `(Lean.Name.num $parentTerm $(natTerm value))

private def moduleRegistryTerm : CommandElabM (TSyntax `term) := do
  let infos := moduleSourceRegistry.getState (← getEnv)
  let entries ← infos.toList.toArray.mapM fun info => do
    let sourceName ← nameTerm info.sourceName
    let definition := mkCIdent info.definitionName
    `( ({sourceName := $sourceName, definition := $definition : Noctium.Modules.Registered}) )
  let modules ← `(([$entries,*] : List Noctium.Modules.Registered))
  `({modules := $modules : Noctium.Modules.Registry})

private def moduleSourceProgramsTerm (specialized : Modules.SpecializedModule) :
    CommandElabM (TSyntax `term) := do
  let entries ← specialized.batches.toArray.mapM fun (sourceName, _) => do
    let sourceNameTerm ← nameTerm sourceName
    let source := mkCIdent sourceName
    `(($sourceNameTerm, $source))
  `(([$entries,*] : List (Lean.Name × Noctium.Helpers.Specialization.Program)))

private def moduleSpecializeTerm (buildInfo : ModuleBuildInfo)
    (specialized : Modules.SpecializedModule) : CommandElabM (TSyntax `term) := do
  let registry ← moduleRegistryTerm
  let request := mkCIdent buildInfo.requestName
  let sources ← moduleSourceProgramsTerm specialized
  `(Noctium.Modules.specializeRequestWithSources {} {} $registry $request $sources)

private def moduleProgramBodyTerm (specializeTerm : TSyntax `term) (sourceName : Name) :
    CommandElabM (TSyntax `term) := do
  let sourceNameTerm ← nameTerm sourceName
  `(match ($specializeTerm) with
    | .ok specialized =>
      match specialized.findBatch $sourceNameTerm with
      | some batch => batch.program
      | none => ({} : Noctium.Helpers.Program)
    | .error _ => ({} : Noctium.Helpers.Program))

private def moduleCircuitBodyTerm (source : Modules.ModuleCircuitSource)
    (programName : Name) : CommandElabM (TSyntax `term) := do
  let program := mkCIdent programName
  let outputName := stringTerm source.outputName
  match source.kind with
  | .witness =>
    `(match Noctium.Witness.prepare $program $outputName $outputName with
      | .ok value => value.circuit
      | .error _ => {name := $outputName, inputs := [], outputs := [], constraints := []})
  | .circuit =>
    `(match Noctium.Helpers.compile $program $outputName with
      | .ok value => value
      | .error _ => {name := $outputName, inputs := [], outputs := [], constraints := []})
  | _ => throwError "module circuit source has an invalid member kind"

scoped syntax (name := moduleSourceCommand) "noctium_module" "from" ident : command

open scoped Noctium

@[command_elab moduleSourceCommand] unsafe def elabModuleSource : CommandElab := fun stx => do
  match stx with
  | `(noctium_module from $source:ident) => do
    let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
    if moduleSourceRegistry.getState (← getEnv) |>.any (·.sourceName == sourceName) then
      throwErrorAt source "Noctium module source identity is already registered"
    let definition ← Evaluation.evalComplete Modules.Definition ``Modules.Definition sourceName
    match Modules.registerDefinition sourceName definition with
    | .error diagnostic => failDisclosure diagnostic
    | .ok _ => pure ()
    modifyEnv fun env => moduleSourceRegistry.addEntry env {
      sourceName
      definitionName := sourceName}
  | _ => throwUnsupportedSyntax

scoped syntax (name := moduleTypeCommand) "noctium_module_type" ident "from" ident
  "with" str "," str : command

@[command_elab moduleTypeCommand] unsafe def elabModuleType : CommandElab := fun stx => do
  checkAsciiNames stx
  match stx with
  | `(noctium_module_type $binding:ident from $requestSource:ident with $viewName:str, $memberName:str) => do
    let aliasName := (← getCurrNamespace) ++ binding.getId.eraseMacroScopes
    let fieldTypes := noctiumNominalFieldTypeRegistry.getState (← getEnv)
    if (← getEnv).contains aliasName || sourceTypeDeclared (← getEnv) aliasName.toString then
      throwErrorAt binding s!"duplicate imported type name '{aliasName}'"
    let requestName ← liftCoreM <| resolveGlobalConstNoOverload requestSource
    let request ← Evaluation.evalComplete Modules.Request ``Modules.Request requestName
    let registry ← moduleRegistryForBuild
    let info ← match Modules.importedType registry request viewName.getString memberName.getString with
      | .ok info => pure info
      | .error diagnostic => failDisclosure diagnostic *> throwError "module type import failed"
    for (_, identity) in info.nominalFieldPaths do
      unless fieldTypes.any (·.1 == identity) do
        throwErrorAt binding
          s!"imported type '{memberName}' refers to unknown nominal Field type '{identity}'"
    let registryTerm ← moduleRegistryTerm
    let requestTerm := mkCIdent requestName
    elabCommand (← `(def $binding : Noctium.Modules.TypeInfo :=
      match Noctium.Modules.importedType $registryTerm $requestTerm $viewName $memberName with
      | .ok info => info
      | .error _ => default))
    if let some nominalUInt := info.nominalUInt? then
      modifyEnv fun env =>
        noctiumNominalUIntTypeRegistry.addEntry env (aliasName.toString, nominalUInt)
    modifyEnv fun env =>
      noctiumImportedModuleTypeRegistry.addEntry env (aliasName.toString, info)
  | _ => throwUnsupportedSyntax

scoped syntax (name := moduleContractCommand) "noctium_module_contract" ident
  "from" ident : command

@[command_elab moduleContractCommand] unsafe def elabModuleContract : CommandElab := fun stx => do
  checkAsciiNames stx
  match stx with
  | `(noctium_module_contract $name:ident from $requestSource:ident) => do
    let requestName ← liftCoreM <| resolveGlobalConstNoOverload requestSource
    let fullName := (← getCurrNamespace) ++ name.getId.eraseMacroScopes
    if (← getEnv).contains fullName then
      throwErrorAt name "generated module contract name collides with an existing declaration"
    let buildInfo : ModuleBuildInfo := {contractName := fullName, requestName}
    let builtModule ← rebuildModuleBuild buildInfo
    let specializeTerm ← moduleSpecializeTerm buildInfo builtModule.specialized
    for (sourceName, programName, _) in builtModule.programs do
      let programIdent := mkIdent (`_root_ ++ programName)
      if (← getEnv).contains programName then
        throwErrorAt name "generated module program name collides with an existing declaration"
      let body ← moduleProgramBodyTerm specializeTerm sourceName
      elabCommand (← `(def $programIdent : Noctium.Helpers.Program := $body))
    for circuitInfo in builtModule.circuits do
      let circuitIdent := mkIdent (`_root_ ++ circuitInfo.declarationName)
      if (← getEnv).contains circuitInfo.declarationName then
        throwErrorAt name "generated module circuit name collides with an existing declaration"
      let body ← moduleCircuitBodyTerm circuitInfo.source circuitInfo.programName
      elabCommand (← `(def $circuitIdent : Noctium.Circuit := $body))
      unsafe checkGeneratedCircuit circuitInfo.declarationName
      let signatureText := (Lean.toJson circuitInfo.signatureArtifact).pretty
      let outputs := circuitInfo.circuit.outputs.map fun item => (item.name, item.ty)
      let some (_, _, program) :=
          builtModule.programs.find? fun (_, programName, _) => programName == circuitInfo.programName
        | throwErrorAt name "missing module program"
      let outputTraces :=
        LeafTrace.ofOutputs program circuitInfo.source.outputName (outputs.map (·.1))
      modifyEnv fun env => circuitRegistry.addEntry env {
        declName := circuitInfo.declarationName
        inputs := circuitInfo.circuit.inputs.map fun input => (input.name, input.ty)
        publicInputs := (circuitInfo.circuit.inputs.filter (·.visibility == .public)).map
          fun input => (input.name, input.ty)
        outputs
        outputTraces
        sourceProgram? := some (circuitInfo.programName, circuitInfo.source.outputName)
        specializationArtifact? := some signatureText}
      if circuitInfo.source.kind == .witness then
        modifyEnv fun env => witnessRegistry.addEntry env {
          circuitName := Name.str .anonymous circuitInfo.source.outputName
          declaration := circuitInfo.declarationName
          sourceName := circuitInfo.programName
          exportName := circuitInfo.source.outputName}
    let quoted := if builtModule.circuits.all (·.source.kind == .circuit) then
        Authoring.QuoteModule.contractValue? builtModule.contract
      else none
    if let some value := quoted then
      let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
      liftCoreM <| Lean.addAndCompile <| Declaration.defnDecl {
        name := fullName
        levelParams := []
        type := Lean.mkConst ``Contract
        value
        hints
        safety := .safe }
      Lean.Elab.addDeclarationRangesFromSyntax fullName name.raw
    else
      let circuitTerms := builtModule.circuits.toArray.map fun circuitInfo => mkCIdent circuitInfo.declarationName
      let contractNameText := stringTerm fullName.toString
      let contractBody ← `(match ($specializeTerm) with
        | .ok specialized =>
          match specialized.plan.assembleContract $contractNameText [$circuitTerms,*] with
          | .ok contract => contract
          | .error _ => {name := $contractNameText : Noctium.Contract}
        | .error _ => {name := $contractNameText : Noctium.Contract})
      elabCommand (← `(def $name : Noctium.Contract := $contractBody))
    let refs ← builtModule.contract.entrypoints.mapM fun ep => do
      let some info := builtModule.circuits.find? (·.source.outputName == ep.circuit.name)
        | throwErrorAt name "module entry has no source circuit"
      pure ({
        contract := fullName
        operation := ep.name
        sourceExport? := some (info.programName, info.source.outputName)} : CallInterfaceSourceRefs)
    unsafe checkGeneratedContract fullName refs
    modifyEnv fun env => contractRegistry.addEntry env fullName
    modifyEnv fun env => moduleBuildRegistry.addEntry env buildInfo
  | _ => throwUnsupportedSyntax

end Noctium
