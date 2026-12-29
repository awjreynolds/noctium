import Noctium.Frontend.Core.Operations

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

private def bindPriorCell (state : EntryEffects) (slot : TSyntax `ident)
    (source : CircuitSourceType) : CommandElabM EntryEffects := do
  ensureFresh state.env slot
  let name := slot.getId.toString
  let state ← bindReadName state name name source.type
  pure {state with
    nominalUIntBindings := bindCircuitNominal state.nominalUIntBindings name source.nominalUInt
    nominalFieldBindings := (name, source.nominalField) :: state.nominalFieldBindings
    contractRefBindings := bindContractRef state.contractRefBindings name source.contractRef}

private unsafe def checkGeneratedMigration (name : Name) : CommandElabM Unit := do
  let value ← Evaluation.evalComplete Migration ``Migration name
  match value.validate Capabilities.source with
  | .error diagnostic => failDisclosure diagnostic
  | .ok _ => modifyEnv fun env => migrationRegistry.addEntry env name

@[command_elab migrationCommand] def elabMigration : CommandElab := fun stx => do
  checkAsciiNames stx
  match stx with
  | `(noctium_migration $name:ident where $slots:nlmigrationcell* end) => do
    let mut state : EntryEffects := {env := []}
    let mut prior : Array (TSyntax `term) := #[]
    let mut next : Array (TSyntax `term) := #[]
    for slot in slots do
      let span ← spanTerm slot
      match slot with
      | `(nlmigrationcell| prior $id:ident : $type:nltype) => do
        unless next.isEmpty do throwErrorAt slot "declare every prior cell before the next cells"
        let source ← readCircuitSourceType type _root_.Bool.true
        state ← bindPriorCell state id source
        prior := prior.push (← `(Noctium.Migration.PriorCell.mk
          $(stringTerm id.getId.toString) $(← tyTerm source.type) $span))
      | `(nlmigrationcell| next $id:ident : $type:nltype := $value:nlexpr) => do
        let source ← readCircuitSourceType type _root_.Bool.true
        let value ← checkedSourceValue state.env state.nominalUIntBindings
          state.contractRefBindings value source state.nominalFieldBindings
        next := next.push (← `(Noctium.Migration.NextCell.mk
          $(stringTerm id.getId.toString) $(← tyTerm source.type) $value $span))
      | _ => throwErrorAt slot "unsupported migration cell"
    let fullName := (← getCurrNamespace) ++ name.getId
    elabCommand (← `(def $name : Noctium.Migration := Noctium.Migration.mk
      $(stringTerm fullName.toString) [$prior,*] [$next,*] $(← spanTerm stx)))
    unsafe checkGeneratedMigration fullName
  | _ => throwUnsupportedSyntax

@[command_elab interfaceCommand] def elabContractInterface : CommandElab := fun stx => do
  checkAsciiNames stx
  match stx with
  | `(noctium_interface $name:ident where $entries:nlinterfaceentry* end) => do
    let interfaceName := (← getCurrNamespace) ++ name.getId
    unless (← interfaceMethods interfaceName).isEmpty do
      throwErrorAt name s!"contract interface '{interfaceName}' is already declared"
    unless entries.size > 0 do
      throwErrorAt name "contract interfaces require at least one entry"
    let mut methods : Array CallInterface := #[]
    for methodDecl in entries do
      let `(nlinterfaceentry| entry $operation:ident accepts [$arguments,*]
          yields [$results,*]) := methodDecl
        | throwErrorAt methodDecl "invalid contract interface entry"
      let operationName := operation.getId.toString
      if methods.any (·.operation == operationName) then
        throwErrorAt operation s!"duplicate contract interface entry '{operationName}'"
      let (argumentFields, argumentContractRefs, argumentNominalUInts, argumentViews) ←
        elaborateInterfaceValues arguments
      let (resultFields, resultContractRefs, resultNominalUInts, resultViews) ←
        elaborateInterfaceValues results
      let argumentCount := (argumentFields.map (Ty.nativeCallFieldCount ∘ Prod.snd)).sum
      let resultCount := (resultFields.map (Ty.nativeCallFieldCount ∘ Prod.snd)).sum
      unless argumentCount ≤ 256 && resultCount ≤ maxEntrypointReturnFields do
        throwErrorAt methodDecl "contract interface ABI exceeds 256 fields"
      methods := methods.push {
        contract := interfaceName
        operation := operationName
        argumentFields
        argumentContractRefs
        argumentNominalUInts
        argumentViews
        resultFields
        resultContractRefs
        resultNominalUInts
        resultViews
      }
    elabCommand (← `(def $name : Noctium.ContractInterface := Noctium.ContractInterface.declared))
    modifyEnv fun env => methods.foldl callInterfaceRegistry.addEntry env
  | _ => throwUnsupportedSyntax

@[command_elab implementsCommand] unsafe def elabContractImplementation : CommandElab := fun stx => do
  match stx with
  | `(noctium_implements $contract:ident implements $interface:ident) => do
    let contractName ← liftCoreM <| resolveGlobalConstNoOverload contract
    unless (contractRegistry.getState (← getEnv)).contains contractName do
      throwErrorAt contract s!"'{contractName}' is not a declared Noctium contract"
    let interfaceName ← liftCoreM <| resolveGlobalConstNoOverload interface
    let some interfaceDeclaration := (← getEnv).find? interfaceName
      | throwErrorAt interface s!"'{interfaceName}' is not a declared Noctium contract interface"
    unless interfaceDeclaration.type == mkConst ``Noctium.ContractInterface do
      throwErrorAt interface s!"'{interfaceName}' is not a declared Noctium contract interface"
    let declarations ← interfaceMethods interfaceName
    if declarations.isEmpty then
      throwErrorAt interface s!"'{interfaceName}' is not a declared Noctium contract interface"
    let implementations := interfaceImplementationRegistry.getState (← getEnv)
    if implementations.any (fun item =>
        item.contract == contractName && item.interface == interfaceName) then
      throwErrorAt interface s!"contract '{contractName}' already implements '{interfaceName}'"
    let contractEntries := callInterfaceRegistry.getState (← getEnv)
    for expected in declarations do
      let some actual := contractEntries.find? (fun item =>
          item.contract == contractName && item.operation == expected.operation)
        | throwErrorAt contract s!"contract '{contractName}' has no entry '{expected.operation}' required by '{interfaceName}'"
      if let some (field, _) := expected.argumentFields.find? (·.1.contains '.') then
        throwErrorAt interface s!"field '{field}' of '{expected.operation}' needs one direct name"
      if expected.supportsCall then
        if let some group := expected.argumentGroup? then
          unless actual.argumentRecord == expected.argumentFields.map Prod.fst do
            throwErrorAt contract s!"entry '{expected.operation}' does not match interface '{interfaceName}'. Take '{group}' as one record with scalar fields in order: {fieldNames expected.argumentFields}"
        if let some group := expected.singleGroup? then
          if actual.resultMembers.isEmpty then
            throwErrorAt contract s!"entry '{expected.operation}' does not match interface '{interfaceName}'. Return '{group}' with direct scalar or opaque fields"
          unless actual.resultViews.map Prod.fst == [group] &&
              actual.resultMembers == expected.resultFields.map Prod.fst do
            throwErrorAt contract s!"entry '{expected.operation}' does not match interface '{interfaceName}'. Return '{group}' with fields in order: {String.intercalate ", " (expected.resultFields.map Prod.fst)}"
      unless sameCallInterfaceShape expected actual do
        throwErrorAt contract s!"entry '{expected.operation}' does not match interface '{interfaceName}'"
      -- Analyze only the requested export and its reachable helpers. A provider in
      -- an unrelated entry or a private argument alone does not disqualify a method.
      if let some (source, exportName) := actual.sourceExport? then
        let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program source
        match Witness.exportNeedsHost program exportName with
        | .error diagnostic => failDisclosure diagnostic
        | .ok Bool.true => throwErrorAt contract s!"entry '{expected.operation}' depends on a witness or private state"
        | .ok Bool.false => pure ()
    modifyEnv fun env => interfaceImplementationRegistry.addEntry env {
      contract := contractName
      interface := interfaceName
    }
  | _ => throwUnsupportedSyntax

/-- Structured source declarations support forward references and lexical IDs.
The generated value enters exactly the same circuit registry and compiler. -/
scoped syntax (name := helperCircuitCommand) "noctium_helper_circuit" ident
  "from" ident "entry" str : command

open scoped Noctium

@[command_elab helperCircuitCommand] unsafe def elabHelperCircuit : CommandElab := fun stx => do
  checkAsciiNames stx
  match stx with
  | `(noctium_helper_circuit $name:ident from $source:ident entry $exportName:str) =>
    let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
    let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
    match ComponentDisclosure.checkProgram program exportName.getString with
    | .ok _ => pure ()
    | .error diagnostic => failDisclosure diagnostic
    let hosted ← match Helpers.compileHostedWithLimits {} program exportName.getString with
      | .ok value => pure value
      | .error diagnostic => failDisclosure diagnostic *> throwError "helper compilation failed"
    let value := hosted.circuit
    let fullName := (← getCurrNamespace) ++ name.getId
    let sourceTerm := mkCIdent sourceName
    elabCommand (← `(def $name : Noctium.Circuit :=
      match Noctium.Helpers.compile $sourceTerm $exportName with
      | .ok value => {value with name := $(stringTerm fullName.toString)}
      | .error _ => {name := $(stringTerm fullName.toString)}))
    checkGeneratedCircuit fullName
    modifyEnv fun env => circuitRegistry.addEntry env {
      declName := fullName
      sourceChecks := some hosted.sourceChecks
      inputs := value.inputs.map fun input => (input.name, input.ty)
      publicInputs := (value.inputs.filter (·.visibility == .public)).map fun input => (input.name, input.ty)
      outputs := value.outputs.map fun item => (item.name, item.ty)
      outputTraces := LeafTrace.ofOutputs program exportName.getString (value.outputs.map (·.name))
      sourceProgram? := some (sourceName, exportName.getString)
    }
  | _ => throwUnsupportedSyntax

/-- Compile a generic source export into one registered monomorphic helper program.
The compiler later checks this generated concrete program again. -/
scoped syntax (name := genericHelperCircuitCommand) "noctium_generic_circuit" ident
  "from" ident "entry" str : command

open scoped Noctium

@[command_elab genericHelperCircuitCommand] unsafe def elabGenericHelperCircuit : CommandElab := fun stx => do
  checkAsciiNames stx
  match stx with
  | `(noctium_generic_circuit $name:ident from $source:ident entry $exportName:str) => do
    let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
    let sourceProgram ← Evaluation.evalComplete Helpers.Specialization.Program
      ``Helpers.Specialization.Program sourceName
    let specialized ← match Helpers.Specialization.specialize sourceProgram exportName.getString with
      | .ok result => pure result
      | .error diagnostic => failDisclosure diagnostic *> throwError "generic helper specialization failed"
    match ComponentDisclosure.checkProgram specialized.program specialized.exportName with
    | .ok _ => pure ()
    | .error diagnostic => failDisclosure diagnostic
    let hosted ← match Helpers.compileHostedWithLimits {} specialized.program specialized.exportName with
      | .ok value => pure value
      | .error diagnostic => failDisclosure diagnostic *> throwError "generic helper compilation failed"
    let value := hosted.circuit
    let fullName := (← getCurrNamespace) ++ name.getId.eraseMacroScopes
    let programName := fullName ++ `specializedProgram
    if (← getEnv).contains programName then
      throwErrorAt name "generated specialized program name collides with an existing declaration"
    let sourceTerm := mkCIdent sourceName
    let programIdent := mkIdent programName
    elabCommand (← `(def $programIdent : Noctium.Helpers.Program :=
      match Noctium.Helpers.Specialization.specialize $sourceTerm $exportName with
      | .ok result => result.program
      | .error _ => {}))
    let programTerm := mkCIdent programName
    elabCommand (← `(def $name : Noctium.Circuit :=
      match Noctium.Helpers.compile $programTerm $exportName with
      | .ok value => {value with name := $(stringTerm fullName.toString)}
      | .error _ => {name := $(stringTerm fullName.toString)}))
    checkGeneratedCircuit fullName
    let signatureText := (Lean.toJson specialized.signatureArtifact).pretty
    modifyEnv fun env => circuitRegistry.addEntry env {
      declName := fullName
      sourceChecks := some hosted.sourceChecks
      inputs := value.inputs.map fun input => (input.name, input.ty)
      publicInputs := (value.inputs.filter (·.visibility == .public)).map fun input => (input.name, input.ty)
      outputs := value.outputs.map fun item => (item.name, item.ty)
      outputTraces := LeafTrace.ofOutputs specialized.program specialized.exportName
        (value.outputs.map (·.name))
      sourceProgram? := some (programName, specialized.exportName)
      specializationArtifact? := some signatureText
    }
  | _ => throwUnsupportedSyntax

/-- Explicit source spelling for component-aware helper circuits. It compiles
through the same checked helper IR and mandatory origin pass. -/
scoped syntax (name := componentCircuitCommand) "noctium_component_circuit" ident
  "from" ident "entry" str : command

@[command_elab componentCircuitCommand] unsafe def elabComponentCircuit : CommandElab := fun stx => do
  match stx with
  | `(noctium_component_circuit $name:ident from $source:ident entry $exportName:str) =>
    elabHelperCircuit (← `(command| noctium_helper_circuit $name from $source entry $exportName))
  | _ => throwUnsupportedSyntax

/-- Portable host-only execution plans never enter the native circuit registry. -/
scoped syntax (name := controlPlanCommand) "noctium_control" ident
  "from" ident "entry" str : command

open scoped Noctium

@[command_elab controlPlanCommand] unsafe def elabControlPlan : CommandElab := fun stx => do
  checkAsciiNames stx
  match stx with
  | `(noctium_control $name:ident from $source:ident entry $exportName:str) =>
    let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
    let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
    match Control.compile program exportName.getString with
    | .error diagnostic => throwErrorAt stx diagnostic.message
    | .ok plan => checkAsciiCircuit {name := ""} [plan]
    let sourceTerm := mkCIdent sourceName
    elabCommand (← `(def $name : Lean.Json :=
      match Noctium.Control.compile $sourceTerm $exportName with
      | .ok value => value
      | .error _ => Lean.Json.null))
    let fullName := (← getCurrNamespace) ++ name.getId
    modifyEnv fun env => controlRegistry.addEntry env fullName
  | _ => throwUnsupportedSyntax

scoped syntax (name := witnessCircuitCommand) "noctium_witness_circuit" ident
  "from" ident "entry" str ("expose" ident)? : command
scoped syntax (name := genericWitnessCircuitCommand) "noctium_witness_circuit" ident
  "from" "generic(" ident ")" "entry" str : command

/-- Share checked registration between generated authoring programs and explicit IR sources.
`describeOutputs` also names each output and its leaves. -/
unsafe def registerWitnessCircuit (name : Syntax) (sourceName : Name) (exportName : String)
    (outputName : String := "") (observationArtifact? : Option String := none)
    (describeOutputs : Helpers.Program → Witness.Prepared →
      CommandElabM (List (String × Ty × Name) × List (String × Name × List String) ×
        List LeafTrace.OutputName × List (String × NominalUIntType)) :=
      fun _ _ => pure ([], [], [], []))
    (specializationArtifact? : Option String := none)
    (useCheckedCircuitValue : _root_.Bool := _root_.Bool.false)
    (nominalUIntInputs : List (String × NominalUIntType) := []) : CommandElabM Unit := do
    let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
    let fullName := (← getCurrNamespace) ++ name.getId
    let prepared ← match Witness.prepare program exportName fullName.toString outputName with
      | .ok value => pure value
      | .error diagnostic => failDisclosure diagnostic *> throwError "typed witness compilation failed"
    checkAsciiCircuit prepared.circuit [prepared.plan, prepared.binding]
    let (logicalOutputs, aggregateOutputs, outputNames, nominalUIntOutputs) ←
      describeOutputs program prepared
    let outputs := prepared.circuit.outputs.map fun value => (value.name, value.ty)
    let sourceTerm := mkCIdent sourceName
    let fullNameTerm := stringTerm fullName.toString
    let exportNameTerm := stringTerm exportName
    let outputNameTerm := stringTerm outputName
    let name : TSyntax `ident := ⟨name⟩
    if useCheckedCircuitValue then do
      let circuitValue := Authoring.QuoteCircuit.circuitValueExpr prepared.circuit
      let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) circuitValue + 1)
      liftCoreM <| Lean.addAndCompile <| Declaration.defnDecl {
        name := fullName
        levelParams := []
        type := Authoring.QuoteCircuit.circuitTypeExpr
        value := circuitValue
        hints
        safety := .safe
      }
      Lean.Elab.addDeclarationRangesFromSyntax fullName name.raw
    else do
      let circuitDefinition ← `(def $name : Noctium.Circuit :=
        match Noctium.Witness.prepare $sourceTerm $exportNameTerm $fullNameTerm $outputNameTerm with
        | .ok value => value.circuit
        | .error _ => {name := $fullNameTerm, inputs := [], outputs := [], constraints := []})
      elabCommand circuitDefinition
    match Disclosure.circuit prepared.circuit with
    | .ok _ => pure ()
    | .error diagnostic => failDisclosure diagnostic
    let some exported := program.exports.find? (·.name == exportName)
      | throwErrorAt name "unknown witness entrypoint"
    let records ← (exported.compositeInputs.filter (·.visibility == .private)).mapM fun input => do
      let checked ← match Types.checkedExpansion {} program.composites input.type input.span with
        | .ok checked => pure checked
        | .error diagnostic => throwError diagnostic.message
      let fields := (Helpers.sourceLeafPaths checked.value input.name).zip
        (Helpers.callViewLeafTypes checked.value)
      pure (CallInputView.mk input.name fields, scalarRecordFields checked.value)
    modifyEnv fun env => circuitRegistry.addEntry env {
      declName := fullName,
      sourceChecks := some prepared.sourceChecks,
      inputs := prepared.circuit.inputs.map fun input => (input.name, input.ty),
      publicInputs := (prepared.circuit.inputs.filter (·.visibility == .public)).map fun input => (input.name, input.ty),
      outputs,
      nominalUIntInputs,
      nominalUIntOutputs,
      logicalOutputs,
      outputTraces := LeafTrace.ofOutputs program exportName (outputs.map (·.1)) outputNames,
      aggregateOutputs,
      witnessCallArguments? := some (exported.inputs.map (·.name)),
      aggregateInputs := records.map Prod.fst,
      recordInputs := records.map fun (view, fields) => (view.name, fields),
      sourceProgram? := some (sourceName, exportName),
      specializationArtifact?}
    modifyEnv fun env => witnessRegistry.addEntry env {
      circuitName := fullName, sourceName, exportName, outputName, observationArtifact?}

@[command_elab witnessCircuitCommand] unsafe def elabWitnessCircuit : CommandElab := fun stx => do
  checkAsciiNames stx
  match stx with
  | `(noctium_witness_circuit $name:ident from $source:ident entry $exportName:str
      $[expose $exposure:ident]?) => do
    if let some option := exposure then
      unless option.getId == `checkedCircuit do
        throwErrorAt option "expected 'checkedCircuit' after 'expose'"
    let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
    registerWitnessCircuit name sourceName exportName.getString
      (useCheckedCircuitValue := Bool.true)
  | _ => throwUnsupportedSyntax

@[command_elab genericWitnessCircuitCommand] unsafe def elabGenericWitnessCircuit :
    CommandElab := fun stx => do
  checkAsciiNames stx
  match stx with
  | `(noctium_witness_circuit $name:ident from generic($source:ident) entry $exportName:str) => do
    let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
    let sourceProgram ← Evaluation.evalComplete Helpers.Specialization.Program
      ``Helpers.Specialization.Program sourceName
    let specialized ← match Helpers.Specialization.specialize sourceProgram exportName.getString with
      | .ok value => pure value
      | .error diagnostic => throwErrorAt source diagnostic.message
    let fullName := (← getCurrNamespace) ++ name.getId.eraseMacroScopes
    let programName := fullName ++ `specializedProgram
    if (← getEnv).contains programName then
      throwErrorAt name "generated specialized program name collides with an existing declaration"
    let programIdent := mkIdent (name.getId.eraseMacroScopes ++ `specializedProgram)
    let sourceIdent := mkCIdent sourceName
    let envBefore ← getEnv
    try
      elabCommand (← `(def $programIdent : Noctium.Helpers.Program :=
        match Noctium.Helpers.Specialization.specialize $sourceIdent $exportName with
        | .ok result => result.program
        | .error _ => {}))
      registerWitnessCircuit name programName specialized.exportName
        (specializationArtifact? := some (Lean.toJson specialized.signatureArtifact).pretty)
        (useCheckedCircuitValue := Bool.true)
    catch error =>
      modifyEnv fun _ => envBefore
      throw error
  | _ => throwUnsupportedSyntax

end Noctium
