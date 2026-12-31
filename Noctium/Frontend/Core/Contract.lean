import Noctium.Frontend.Core.Returns
import Noctium.Frontend.Core.Constructor
import Noctium.Frontend.Core.EntryChecks
import Noctium.Frontend.Core.StateDeclarations

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

abbrev WhenSites := List (Nat × _root_.Bool)

initialize whenRegistry : SimplePersistentEnvExtension
    (Name × String × WhenSites) (Array (Name × String × WhenSites)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

private def registerWhens (name : Name) (op : String) (sites : Array (Nat × _root_.Bool)) :
    CommandElabM Unit := do
  unless sites.isEmpty do
    modifyEnv fun env => whenRegistry.addEntry env (name, op, sites.toList)

@[command_elab contractCommand, command_elab documentedContract] unsafe def elabContract : CommandElab := fun source => do
  let (stx, doc?) ← readDocumentation source
  elaborateDeclaration stx <| match stx with
  | `(noctium_contract $name:ident where $states:nlstate* $entries:nlentry* end) => do
    let ⟨coinState, schema, nominalUIntCells, nominalFieldCells,
      nominalUIntLists, nominalCollections, contractRefState, recordFieldTypes,
      recordKeyFieldTypes, merkleLeafTypes, concreteSchema, constructorSyntax?,
      stateList⟩ ← readContractState name states
    let entryNominalUIntMaps := directNominalUIntMaps schema nominalCollections
    let entryNominalFieldCells := nominalFieldCells.map fun (storage, field) => (storage, field.name)
    let entryNominalFieldMapKeys := directNominalFieldMapLabels schema nominalCollections
      (·.pathFieldKeys.head?.join)
    let entryNominalFieldMapValues := directNominalFieldMapLabels schema nominalCollections
      (·.scalarFieldValue)
    let bindHelper := fun (sourceName : Name) (program : Helpers.Program) => do
      let program := program.withNominalUIntState nominalUIntCells entryNominalUIntMaps
      let program := program.withNominalFieldState entryNominalFieldCells
      let program := program.withNominalFieldMapKeys entryNominalFieldMapKeys
      let program := program.withNominalFieldMapValues entryNominalFieldMapValues
      let sourceTerm := mkCIdent sourceName
      let quoteNominal (nominal : NominalUIntType) : CommandElabM (TSyntax `term) :=
        `(({name := $(stringTerm nominal.name), maximum := $(natTerm nominal.maximum)}
          : Noctium.NominalUIntType))
      let quoteOptionalNominal (nominal : Option NominalUIntType) :
          CommandElabM (TSyntax `term) :=
        match nominal with
        | none => `(none)
        | some label => do `(some $(← quoteNominal label))
      let nominalUIntCellTerms ← nominalUIntCells.toArray.mapM fun (storage, nominal) => do
        `(($(stringTerm storage), $(← quoteNominal nominal)))
      let nominalUIntMapTerms ← entryNominalUIntMaps.toArray.mapM fun (storage, nominalMap) => do
        let key ← quoteOptionalNominal nominalMap.key
        let value ← quoteOptionalNominal nominalMap.value
        `(($(stringTerm storage), ({key := $key, value := $value} : Noctium.NominalUIntMap)))
      let nominalFieldCellTerms ← entryNominalFieldCells.toArray.mapM fun (storage, nominal) => do
        `(($(stringTerm storage), $(stringTerm nominal)))
      let nominalFieldMapKeyTerms ← entryNominalFieldMapKeys.toArray.mapM fun (storage, nominal) => do
        `(($(stringTerm storage), $(stringTerm nominal)))
      let nominalFieldMapValueTerms ← entryNominalFieldMapValues.toArray.mapM fun (storage, nominal) => do
        `(($(stringTerm storage), $(stringTerm nominal)))
      let taggedProgram ← `(Noctium.Helpers.Program.withNominalFieldMapValues
        (Noctium.Helpers.Program.withNominalFieldMapKeys
          (Noctium.Helpers.Program.withNominalFieldState
            (Noctium.Helpers.Program.withNominalUIntState $sourceTerm
              [$nominalUIntCellTerms,*] [$nominalUIntMapTerms,*])
            [$nominalFieldCellTerms,*])
          [$nominalFieldMapKeyTerms,*])
        [$nominalFieldMapValueTerms,*])
      pure (program, taggedProgram)
    let mut entryTerms : Array (TSyntax `term) := #[]
    let mut entryNames : List Name := []
    let mut interfaceSourceRefs : List CallInterfaceSourceRefs := []
    let mut functions : List LedgerFunction := []
    for entryStx in entries do
      match entryStx with
      | `(nlentry| noctium_function $id:ident ($params:nlfunctionparam,*) : Unit where $body:nlstatement* end) =>
        unless entryNames.isEmpty do throwErrorAt id "declare ledger functions before entries"
        if functions.any (·.name == id.getId) then throwErrorAt id "duplicate ledger function"
        let parameters ← params.getElems.toList.mapM fun (param : TSyntax `nlfunctionparam) => do
          let `(nlfunctionparam| $arg:ident : $ty:nltype) := param | throwUnsupportedSyntax
          let target ← readCircuitSourceType ty _root_.Bool.true _root_.Bool.true
          if target.contractRef.isSome then throwErrorAt ty "ledger functions require scalar parameters"
          pure (arg.getId.toString, target)
        unless uniqueNames (parameters.map Prod.fst) do throwErrorAt id "duplicate ledger function parameter"
        checkLedgerFunctionBody body
        let bindings ← addReferences [] (parameters.map fun (n, ty) => (n, ty.type))
        discard <| elaborateStatements schema none 1 body {
          env := bindings
          nominalUIntBindings := parameters.map fun (n, ty) => (n, ty.nominalUInt)
          nominalFieldBindings := parameters.map fun (n, ty) => (n, ty.nominalField)
          nominalUIntCells, nominalFieldCells, nominalUIntLists, nominalCollections
          contractRefState, recordFieldTypes, recordKeyFieldTypes, merkleLeafTypes, coinState
        } []
        functions := {name := id.getId, parameters, body} :: functions
      | `(nlentry| entry $id:ident uses $circuit:ident $argumentKeyword:ident [$args,*] where $statements:nlstatement* $returns:nlreturn* end) =>
        unless argumentKeyword.getId == `arguments do
          throwErrorAt argumentKeyword "expected 'arguments' before the call input list"
        checkEntryName entryNames id
        entryNames := id.getId :: entryNames
        let info ← entryCircuit circuit
        unless args.getElems.size ≤ 256 && uniqueNames (args.getElems.toList.map (·.getId.toString)) do
          throwErrorAt id "invalid logical call argument list"
        let mut callInputTerms : Array (TSyntax `term) := #[]
        let mut callInputViews : Array (TSyntax `term) := #[]
        for argument in args.getElems do
          let labelName := argument.getId.toString
          if let some view := info.aggregateInputs.find? (·.name == labelName) then
            let fields ← view.fields.mapM fun (field, ty) => do
              let typeTerm ← tyTerm ty
              `(($(stringTerm field), $typeTerm))
            let fields := fields.toArray
            callInputTerms := callInputTerms ++ (view.fields.map (stringTerm ∘ Prod.fst)).toArray
            callInputViews := callInputViews.push (← `(Noctium.CallInputView.mk $(stringTerm labelName) [$fields,*]))
          else
            if let some allowed := info.witnessCallArguments? then
              unless allowed.contains labelName do
                throwErrorAt argument "hosted call argument must name a scalar or private aggregate source parameter"
            callInputTerms := callInputTerms.push (stringTerm labelName)
        let env ← addReferences [] (Frontend.Core.Internal.CircuitInfo.readableInputs info ++ info.outputs)
        let env ← addLogicalReferences env info.logicalOutputs
        let reserved := statements.toList.flatMap (fun statement => syntaxIdentifiers statement.raw) ++
          returns.toList.flatMap (fun statement => syntaxIdentifiers statement.raw)
        let initial : EntryEffects := {
          env := env
          nominalUIntBindings := circuitNominalEnvironment info
          nominalFieldBindings :=
            (info.nominalFieldInputs.map fun (field, nominalField) => (field, some nominalField)) ++
            (info.nominalFieldOutputs.map fun (field, nominalField) => (field, some nominalField))
          nominalUIntCells := nominalUIntCells
          nominalFieldCells := nominalFieldCells
          nominalUIntLists := nominalUIntLists
          nominalCollections := nominalCollections
          contractRefBindings := info.contractRefBindings
          contractRefState := contractRefState
          recordFieldTypes := recordFieldTypes
          recordKeyFieldTypes := recordKeyFieldTypes
          merkleLeafTypes := merkleLeafTypes
          usedLocalNames := reserved
          offeredCoins := info.offeredCoins
          coinState := coinState
          sequences := info.aggregateInputs
          callerValues := env.map (·.2.2)
          traces := info.outputTraces
        }
        let lowered ← elaborateStatements schema none 0 statements initial functions
        let lowered ← elaborateReturns ((← getCurrNamespace) ++ name.getId).toString returns info lowered
          _root_.Bool.true
        registerAssertions ((← getCurrNamespace) ++ name.getId) (some id.getId.toString)
          lowered.diagnostics.toList
        registerWhens ((← getCurrNamespace) ++ name.getId) id.getId.toString lowered.whenSites
        unusedCoinError lowered.unusedCoins
        interfaceSourceRefs := interfaceSourceRefs ++ [{
          contract := (← getCurrNamespace) ++ name.getId
          operation := id.getId.toString
          sourceExport? := info.sourceProgram? <|> info.stateProgram?
          argumentContractRefs := info.contractRefBindings
          resultContractRefs := lowered.returnContractRefs
          argumentNominalUInts := info.nominalUIntInputs
          argumentRecords := info.recordInputs
          resultNominalUInts := lowered.returnNominalUInts
          argumentNominalFields := info.nominalFieldInputs
          resultNominalFields := lowered.returnNominalFields
        }]
        let circuitTerm := mkCIdentFrom circuit info.declName
        let circuitTerm ← `({$circuitTerm with inputs := ($circuitTerm).inputs ++ List.flatMap Noctium.CallContinuation.inputs [$lowered.sites,*]})
        let entryName := stringTerm id.getId.toString
        let entrySpan ← spanTerm entryStx
        entryTerms := entryTerms.push (← `(Noctium.Entrypoint.mk $entryName $circuitTerm
          [$callInputTerms,*] [$callInputViews,*] [$lowered.terms,*] [$lowered.returns,*] [$lowered.returnViews,*] $entrySpan
          [$lowered.spans,*] [$lowered.guards,*] [$lowered.sites,*]))
      | `(nlentry| entry $id:ident uses $circuit:ident where $statements:nlstatement* $returns:nlreturn* end) =>
        checkEntryName entryNames id
        entryNames := id.getId :: entryNames
        let info ← entryCircuit circuit
        let env ← addReferences [] (Frontend.Core.Internal.CircuitInfo.readableInputs info ++ info.outputs)
        let env ← addLogicalReferences env info.logicalOutputs
        let reserved := statements.toList.flatMap (fun statement => syntaxIdentifiers statement.raw) ++
          returns.toList.flatMap (fun statement => syntaxIdentifiers statement.raw)
        let initial : EntryEffects := {
          env := env
          nominalUIntBindings := circuitNominalEnvironment info
          nominalFieldBindings :=
            (info.nominalFieldInputs.map fun (field, nominalField) => (field, some nominalField)) ++
            (info.nominalFieldOutputs.map fun (field, nominalField) => (field, some nominalField))
          nominalUIntCells := nominalUIntCells
          nominalFieldCells := nominalFieldCells
          nominalUIntLists := nominalUIntLists
          nominalCollections := nominalCollections
          contractRefBindings := info.contractRefBindings
          contractRefState := contractRefState
          recordFieldTypes := recordFieldTypes
          recordKeyFieldTypes := recordKeyFieldTypes
          merkleLeafTypes := merkleLeafTypes
          usedLocalNames := reserved
          offeredCoins := info.offeredCoins
          coinState := coinState
          sequences := info.aggregateInputs
          callerValues := env.map (·.2.2)
          traces := info.outputTraces
        }
        let lowered ← elaborateStatements schema none 0 statements initial functions
        let lowered ← elaborateReturns ((← getCurrNamespace) ++ name.getId).toString returns info lowered
          _root_.Bool.true
        registerAssertions ((← getCurrNamespace) ++ name.getId) (some id.getId.toString)
          lowered.diagnostics.toList
        registerWhens ((← getCurrNamespace) ++ name.getId) id.getId.toString lowered.whenSites
        unusedCoinError lowered.unusedCoins
        interfaceSourceRefs := interfaceSourceRefs ++ [{
          contract := (← getCurrNamespace) ++ name.getId
          operation := id.getId.toString
          sourceExport? := info.sourceProgram? <|> info.stateProgram?
          argumentContractRefs := info.contractRefBindings
          resultContractRefs := lowered.returnContractRefs
          argumentNominalUInts := info.nominalUIntInputs
          resultNominalUInts := lowered.returnNominalUInts
          argumentNominalFields := info.nominalFieldInputs
          resultNominalFields := lowered.returnNominalFields
        }]
        let circuitTerm := mkCIdentFrom circuit info.declName
        let circuitTerm ← `({$circuitTerm with inputs := ($circuitTerm).inputs ++ List.flatMap Noctium.CallContinuation.inputs [$lowered.sites,*]})
        entryTerms := entryTerms.push (← `({ name := $(stringTerm id.getId.toString), circuit := $circuitTerm, continuations := [$lowered.sites,*], effects := [$lowered.terms,*], returns := [$lowered.returns,*], returnViews := [$lowered.returnViews,*], span := $(← spanTerm entryStx), effectSpans := [$lowered.spans,*], effectGuards := [$lowered.guards,*] : Noctium.Entrypoint }))
      | `(nlentry| entry $id:ident from $source:ident entry $exportName:str end) =>
        checkEntryName entryNames id
        entryNames := id.getId :: entryNames
        let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
        let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
        let (program, taggedProgram) ← bindHelper sourceName program
        let value ← match Witness.compileStateEntrypoint program exportName.getString concreteSchema with
          | .ok value => pure value
          | .error diagnostic => failDisclosure diagnostic *> throwError "structured ledger compilation failed"
        for effect in value.effects do
          match effect with
          | .readCell storage _ _ | .writeCell storage _ _ =>
            if (contractRefState.lookup storage).isSome then
              throwErrorAt entryStx "structured helpers do not support typed contract reference cells"
          | .readPath storage .. | .memberPath storage .. | .mapIsEmpty storage .. |
              .mapSize storage .. | .insertPath storage .. | .writePath storage .. |
              .emptyMapPath storage .. | .setInsert storage .. | .removePath storage .. =>
            if let some metadata := nominalCollections.lookup storage then
              if metadata.scalarFieldValue.isSome || metadata.pathFieldKeys.any Option.isSome then
                throwErrorAt entryStx "structured helpers do not support nominal Field collection paths"
              throwErrorAt entryStx "structured helpers do not support nominal UInt collection paths"
          | _ => pure ()
        let localCircuitName := name.getId ++ id.getId ++ `circuit
        let fullCircuitName := (← getCurrNamespace) ++ localCircuitName
        let circuitId := mkIdent localCircuitName
        let circuitName := stringTerm fullCircuitName.toString
        elabCommand (← `(def $circuitId : Noctium.Circuit :=
          match Noctium.Witness.compileStateEntrypoint $taggedProgram $exportName $stateList with
          | .ok compiledEntry => {compiledEntry.circuit with name := $circuitName}
          | .error _ => {name := $circuitName}))
        unsafe checkGeneratedCircuit fullCircuitName
        modifyEnv fun env => circuitRegistry.addEntry env {
          declName := fullCircuitName
          inputs := value.circuit.inputs.map fun input => (input.name, input.ty)
          publicInputs := (value.circuit.inputs.filter (·.visibility == .public)).map fun input => (input.name, input.ty)
          outputs := []
          stateProgram? := some (sourceName, exportName.getString)
          stateNominalUIntCells := nominalUIntCells
          stateNominalFieldCells := nominalFieldCells
          stateNominalUIntMaps := entryNominalUIntMaps
          stateNominalFieldMapKeys := entryNominalFieldMapKeys
          stateNominalFieldMapValues := entryNominalFieldMapValues}
        interfaceSourceRefs := interfaceSourceRefs ++ [{
          contract := (← getCurrNamespace) ++ name.getId
          operation := id.getId.toString
          sourceExport? := some (sourceName, exportName.getString)
        }]
        let circuitTerm := mkCIdent fullCircuitName
        entryTerms := entryTerms.push (← `(
          match Noctium.Witness.compileStateEntrypoint $taggedProgram $exportName $stateList with
          | .ok compiledEntry => {compiledEntry with name := $(stringTerm id.getId.toString), circuit := $circuitTerm}
          | .error _ => {name := $(stringTerm id.getId.toString), circuit := $circuitTerm}))
      | _ => throwErrorAt entryStx "unsupported Noctium entrypoint"
    let constructorTerm ← match constructorSyntax? with
      | none => `(some ({} : Noctium.Constructor))
      | some ctor => match ctor with
        | `(nlstate| constructor from $source:ident entry $exportName:str) => do
          let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
          let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
          let (program, sourceTerm) ← bindHelper sourceName program
          match Helpers.compileConstructor program exportName.getString concreteSchema with
          | .error diagnostic => throwErrorAt source diagnostic.message
          | .ok result =>
            for init in result.initializers do
              if (contractRefState.lookup init.state).isSome then
                throwErrorAt source "structured helpers do not support typed contract reference cells"
          `(match Noctium.Helpers.compileConstructor $sourceTerm $exportName $stateList with
            | .ok ctor => some ctor
            | .error diagnostic => panic! diagnostic.message)
        | _ =>
          if let `(nlstate| constructor($_:nlconstructorparam,*) where $inits:nlconstructorinit* end) := ctor then
            for init in inits do
              if (syntaxIdentifiers init.raw).any coinState.contains then
                throwErrorAt init "a constructor cannot store a coin"
          elaborateConstructor name ctor schema nominalUIntCells nominalFieldCells nominalUIntLists nominalCollections
            contractRefState recordFieldTypes recordKeyFieldTypes merkleLeafTypes functions
    let span ← spanTerm stx
    let fullName := (← getCurrNamespace) ++ name.getId
    elabCommand (← `($[$doc?:docComment]? def $name : Noctium.Contract := Noctium.Contract.mk
      $(stringTerm fullName.toString) $stateList $constructorTerm [$entryTerms,*] $span))
    unsafe checkGeneratedContract fullName interfaceSourceRefs coinState
    modifyEnv fun e => contractRegistry.addEntry e fullName
  | _ => throwUnsupportedSyntax

end Noctium
