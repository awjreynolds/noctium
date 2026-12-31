import Noctium.Frontend.Core.Documentation
import Noctium.Frontend.Core.Expressions
import Noctium.Frontend.ReservedNames
import Noctium.Frontend.RuleSites

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

namespace Frontend.Core.Internal

def ensureFresh (env : Bindings) (id : TSyntax `ident) : CommandElabM Unit := do
  if env.any (fun p => p.1 == id.getId.toString || p.1.startsWith (id.getId.toString ++ ".")) then
    throwErrorAt id "duplicate Noctium value '{id.getId}'"

/-- Reports a diagnostic at its own line when it lies in the current file. -/
def failDisclosure (diagnostic : Diagnostic) : CommandElabM Unit := do
  let span := diagnostic.span
  let mut site ← getRef
  if span.file == (← getFileName) && span.line > 0 then
    let position := (← getFileMap).ofPosition ⟨span.line, span.column - 1⟩
    site := .atom (.synthetic position position) ""
  throwErrorAt site "{diagnostic.span.file}:{diagnostic.span.line}:{diagnostic.span.column}: {diagnostic.message}"

/-- Evaluate only the typed AST definitions constructed by these elaborators. -/
unsafe def checkGeneratedCircuit (name : Name) : CommandElabM Unit := do
  let value ← Evaluation.evalComplete Circuit ``Circuit name
  checkAsciiCircuit value
  match Disclosure.circuit value with
  | .ok _ => pure ()
  | .error diagnostic => failDisclosure diagnostic

end Frontend.Core.Internal

private def isCompactKey (ty : Ty) : _root_.Bool :=
  ty.isOpaqueString || ty.isOpaqueBytes || ty.isJubjub

private def supportsCompactKeys (coin : _root_.Bool) : LedgerValueType → _root_.Bool
  | .map _ child => supportsCompactKeys coin child
  | .composite .. => coin
  | .scalar ty => !ty.isOpaqueBytes
  | .set _ | .recordSet .. => _root_.Bool.true
  | .recordMapKey _ _ ty => !ty.isOpaqueBytes
  | _ => _root_.Bool.false

private def hasCompactTreeKey : LedgerValueType → _root_.Bool
  | .map ty child => isCompactKey ty || hasCompactTreeKey child
  | .set ty => isCompactKey ty
  | .recordSet env type | .recordMapKey env type _ | .recordMapComposite env type _ _ =>
    (LedgerValueType.recordSetKeyFields env type).toOption.any fun fields =>
      fields.any fun (_, ty) => ty != .jubjubPoint && isCompactKey ty
  | _ => _root_.Bool.false

private def warnUninitializedCells (contract : Contract) : CommandElabM Unit := do
  let ctor := contract.constructor.getD {}
  let initialized := ctor.initializers.map (·.state) ++ ctor.actions.filterMap fun
    | .initializeCellFromMapMember action => some action.state
    | .initializeCellFromCounter state _ | .initializeRecordCell state _ => some state
    | _ => none
  let steps := ctor.actions.filterMap fun
    | .step effect _ => some effect
    | _ => none
  let effects := steps ++ contract.entrypoints.flatMap (·.effects)
  let written := effects.filterMap Effect.writeTarget
  let reads := effects.filterMap fun
    | .readCell state .. | .readCompositePath state _ [] .. => some state
    | _ => none
  for slot in reads.eraseDups do
    unless initialized.contains slot || written.contains slot do
      logWarning m!"contract '{contract.name}' reads cell '{slot}', but no constructor initializes it and no entrypoint writes it. Fresh deployments keep the default value."

namespace Frontend.Core.Internal

unsafe def checkGeneratedContract (name : Name)
    (sourceRefs : List CallInterfaceSourceRefs := []) (coinState : List String := []) : CommandElabM Unit := do
  let value ← Evaluation.evalComplete Contract ``Contract name
  for decl in value.state do
    let unsupported := match decl.kind with
      | .map ty valueTy => isCompactKey ty && valueTy.isOpaqueBytes
      | .tree schema => hasCompactTreeKey schema && !supportsCompactKeys (coinState.contains decl.name) schema
      | _ => _root_.Bool.false
    if unsupported then
      throwError "state '{decl.name}' uses a Map or Set key unsupported by the native runtime"
  match value.validate Capabilities.source with
  | .error diagnostic => failDisclosure diagnostic
  | .ok _ =>
    match Disclosure.contract value with
    | .error diagnostic => failDisclosure diagnostic
    | .ok _ =>
      warnUninitializedCells value
      for entrypoint in value.entrypoints do
        let interfaceRefs := sourceRefs.find? fun refs =>
          refs.contract == name && refs.operation == entrypoint.name
        let views ← entrypoint.returnViews.mapM fun view => do
          let checked ← match Types.checkedExpansion Types.defaultLimits view.environment view.type entrypoint.span with
            | .ok checked => pure checked
            | .error diagnostic => throwError diagnostic.message
          let members := match checked.value with
            | .structure _ fields =>
              if view.packedBytesFields.isEmpty && fields.all (fun (_, layout) => match layout with
                | .scalar _ | .opaque _ => _root_.Bool.true
                | _ => _root_.Bool.false) then fields.map Prod.fst else []
            | _ => []
          let identities := (members.zip view.fields).filterMap fun (logicalName, physical) =>
            (view.nominalUIntFields.find? (·.path == [logicalName])).map fun identity =>
              (physical, identity.nominalUInt)
          pure ((view.name, view.fields.zip (Helpers.callViewLeafTypes checked.value)), members, identities)
        let resultViews := views.map Prod.fst
        let resultMembers := views.flatMap (·.2.1)
        let resultIdentities := views.flatMap (·.2.2)
        modifyEnv fun env => callInterfaceRegistry.addEntry env {
          contract := name, operation := entrypoint.name
          sourceExport? := interfaceRefs.bind (·.sourceExport?)
          argumentFields := entrypoint.callArguments.map fun input => (input.name, input.ty)
          argumentContractRefs := (interfaceRefs.map (·.argumentContractRefs)).getD [] |>.filterMap
            fun (field, interface) =>
              if entrypoint.callArguments.any (·.name == field) then some (field, interface) else none
          argumentNominalUInts := (interfaceRefs.map (·.argumentNominalUInts)).getD [] |>.filterMap
            fun (field, nominalUInt) =>
              if entrypoint.callArguments.any (·.name == field) then some (field, nominalUInt) else none
          argumentNominalFields := (interfaceRefs.map (·.argumentNominalFields)).getD [] |>.filterMap
            fun (field, nominalField) =>
              if entrypoint.callArguments.any (·.name == field) then some (field, nominalField) else none
          argumentViews := entrypoint.callInputViews.map fun view => (view.name, view.fields)
          argumentRecord := (do
            let [view] := entrypoint.callInputViews | none
            (← interfaceRefs).argumentRecords.lookup view.name).getD []
          resultFields := entrypoint.returns.map fun result => (result.name, result.ty)
          resultContractRefs := (interfaceRefs.map (·.resultContractRefs)).getD []
          resultNominalUInts := (interfaceRefs.map (·.resultNominalUInts)).getD [] ++ resultIdentities
          resultNominalFields := (interfaceRefs.map (·.resultNominalFields)).getD []
          resultViews
          resultMembers
        }

end Frontend.Core.Internal

/-- This assumption authorizes one digest at an ordinary circuit output.
The caller supplies fresh, independent randomness. Require a dedicated
private input and direct payload inputs so aliases and control expressions
cannot hide another use of the opening or gain release through the wrapper. -/
private def authorizeCommitmentOutput (value : TSyntax `nlexpr)
    (inputs publicInputs : List (String × Ty)) (sourceNames : List String) :
    CommandElabM (TSyntax `nlexpr) := do
  let `(nlexpr| assumeFreshOpening($commitment)) := value | return value
  let (opening, payloads, requiredType) ← match commitment with
    | `(nlexpr| persistentCommitFab($_:ident, $_:ident, $opening, [$values,*])) =>
      pure (opening, values.getElems, Ty.bytes 32)
    | `(nlexpr| transientCommitFab($_:ident, $_:ident, $opening, [$values,*])) =>
      pure (opening, values.getElems, Ty.native)
    | _ => throwErrorAt commitment "assumeFreshOpening requires a persistent or transient FAB commitment"
  let `(nlexpr| $id:ident) := opening
    | throwErrorAt opening "fresh opening requires a direct private input"
  let name := id.getId.toString
  unless (inputs.lookup name).isSome && (publicInputs.lookup name).isNone do
    throwErrorAt opening "fresh opening requires a direct private input"
  -- Avoid implicit UInt-to-Native widening of a low-entropy opening.
  unless inputs.lookup name == some requiredType do
    throwErrorAt opening "fresh opening requires the exact opening type without coercion"
  -- Exactly the declaration and this opening, including later statements.
  unless sourceNames.count name == 2 do
    throwErrorAt opening "fresh opening must have a single use in the circuit"
  for payload in payloads do
    let `(nlexpr| $field:ident) := payload
      | throwErrorAt payload "fresh commitment payload requires direct circuit inputs"
    unless (inputs.lookup field.getId.toString).isSome do
      throwErrorAt payload "fresh commitment payload requires direct circuit inputs"
  withRef value `(nlexpr| disclose($commitment))

namespace Frontend.Core.Internal

def withContractAddresses (refs : List (String × Name)) (traces : List (String × LeafTrace)) :
    List (String × LeafTrace) :=
  refs.map (fun (name, _) => (name, .ofRole (.nominal .contractAddress))) ++ traces

end Frontend.Core.Internal

initialize assertionRegistry : SimplePersistentEnvExtension
    (Name × Option String × List Json) (Array (Name × Option String × List Json)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

private def circuitScope (env : Bindings) (nominalUInts : CircuitNominalEnv)
    (nominalFields : List (String × Option NominalFieldType)) (contractRefs : List (String × Name))
    (traces : List (String × LeafTrace)) : NameScope := {
  bindings := env, nominalUInts, nominalFields
  traces := measuredTraces (withContractAddresses contractRefs traces)}

namespace Frontend.Core.Internal

structure LedgerFunction where
  name : Name
  parameters : List (String × CircuitSourceType)
  body : Array (TSyntax `nlstatement)

end Frontend.Core.Internal

private def sourceAssertion? (stx : Syntax) : CommandElabM (Option Json) := do
  let message? := match stx with
    | `(nlcstmt| assert $_:nlexpr, $message:str)
    | `(nleffect| assert $_:nlexpr, $message:str)
    | `(nleffect| when $_:nlexpr assert $_:nlexpr, $message:str)
    | `(nleffect| assert missing($_:ident [ $_:nlexpr ]), $message:str)
    | `(nlexpr| assert($_:nlexpr, $message:str, $_:nlexpr)) => some message
    | _ => none
  let some message := message? | return none
  Frontend.refuseReservedName message
  let pos := (← getFileMap).toPosition (stx.getPos?.getD 0)
  let span := Json.mkObj [("file", toJson (← getFileName)), ("line", toJson pos.line),
    ("column", toJson (pos.column + 1))]
  pure (some (Json.mkObj [("span", span), ("message", toJson message.getString)]))

namespace Frontend.Core.Internal

def sourceAssertions (stx : Syntax) : CommandElabM (List Json) := do
  let mut diagnostics := #[]
  for node in stx.topDown do
    if let some diagnostic ← sourceAssertion? node then
      diagnostics := diagnostics.push diagnostic
  return diagnostics.toList

def registerAssertions (name : Name) (operation : Option String)
    (diagnostics : List Json) : CommandElabM Unit := do
  unless diagnostics.isEmpty do
    modifyEnv fun env => assertionRegistry.addEntry env (name, operation, diagnostics)

end Frontend.Core.Internal

private initialize failedDeclarations : EnvExtension NameSet ←
  registerEnvExtension (pure {})

def hasFailedDeclaration : CommandElabM _root_.Bool := do
  return !(failedDeclarations.getState (← getEnv)).isEmpty

private def checkContractSyntax (source : Syntax) : CommandElabM Unit := do
  let some bad := source.find? (fun node => [``unknownSizedType, ``solidityEquality,
      ``infixSubtraction, ``unclosedConstructor, ``circuitCallWithMessage, ``entryCallWithMessage,
      ``constructorCallWithMessage].contains node.getKind)
    | return
  if bad.isOfKind ``unknownSizedType then
    let name := bad[0].getId.toString
    let width := bad[1].isNatLit?.getD 0
    let choices := ["UInt", "UIntRange", "Bytes"].map fun ty => s!"{ty} {width}"
    let typed := s!"{name} {width}"
    throwErrorAt bad s!"Unknown sized type '{typed}'.{spellingHint typed choices}"
  if bad.isOfKind ``unclosedConstructor then
    throwErrorAt bad "Unclosed constructor.\nhelp: Add 'end' before the next declaration."
  if bad.isOfKind ``infixSubtraction then
    throwErrorAt bad[1] "unexpected token '-' in a contract expression"
  if bad.isOfKind ``solidityEquality then
    throwErrorAt bad[1] "Unexpected '=='.\nhelp: Use eq(a, b) for equality in a contract."
  let operation := bad[0].getId
  throwErrorAt bad s!"Unexpected '{operation}'.\nhelp: Use assert condition, \"message\" in a contract."

namespace Frontend.Core.Internal

def elaborateDeclaration (stx : Syntax) (body : CommandElabM Unit) : CommandElabM Unit := do
  let run := do
    checkContractSyntax stx
    checkAsciiNames stx
    body
  if (← readThe Lean.Elab.Command.Context).currRecDepth != 1 then return ← run
  let failed := failedDeclarations.getState (← getEnv)
  if stx.isOfKind ``contractCommand && !failed.isEmpty then
    for item in stx[4].getArgs do
      if item[2].isToken "uses" && failed.contains item[3].getId then return
  withLogging run
  if stx.hasMissing || (← get).messages.hasErrors then
    let name := if stx.isOfKind ``circuitCommand then stx[1].getId else Name.anonymous
    modifyEnv fun env => failedDeclarations.setState env (failed.insert name)

end Frontend.Core.Internal

@[command_elab circuitCommand, command_elab documentedCircuit] def elabCircuit : CommandElab := fun source => do
  let (stx, doc?) ← readDocumentation source
  elaborateDeclaration stx <| match stx with
  | `(noctium_circuit $name:ident where $stmts:nlcstmt* end) => do
    let sourceNames := syntaxIdentifiers stx
    let mut env : Bindings := []
    let mut nominalEnv : CircuitNominalEnv := []
    let mut inputs : Array (TSyntax `term) := #[]
    let mut inputInfo := []
    let mut publicInputInfo := []
    let mut nominalUIntInputInfo := []
    let mut nominalEnumEnv : List (String × Option NominalEnumType) := []
    let mut nominalEnumInputInfo := []
    let mut nominalFieldEnv : List (String × Option NominalFieldType) := []
    let mut nominalFieldInputInfo := []
    let mut contractRefEnv : List (String × Name) := []
    let mut contractRefInfo : List (String × Name) := []
    let mut tupleInputs : List CircuitTupleInput := []
    let mut aggregateInputInfo : List CallInputView := []
    let mut offeredCoins : List String := []
    let mut outputs : Array (TSyntax `term) := #[]
    let mut outputInfo : List (String × Ty) := []
    let mut nominalUIntOutputInfo := []
    let mut nominalEnumOutputInfo := []
    let mut nominalFieldOutputInfo := []
    let mut traces : List (String × LeafTrace) := []
    let mut outputTraces : List (String × LeafTrace) := []
    let mut sites : Array RuleLocation := #[]
    let mut constraints : Array (TSyntax `term × TSyntax `term × TSyntax `term) := #[]
    for stmt in stmts do
      match stmt with
      | `(nlcstmt| public $id:ident : $ty:nltype)
      | `(nlcstmt| private $id:ident : $ty:nltype) =>
        ensureFresh env id
        let isPublic := stmt.raw[0].getAtomVal == "public"
        let visibility ← if isPublic then `(Noctium.Visibility.public) else `(Noctium.Visibility.private)
        let span ← spanTerm stmt
        if let some fieldTypes := circuitTupleInputFields? ty then do
          unless !fieldTypes.isEmpty do
            throwErrorAt ty "ordinary circuit tuple inputs require at least one scalar field"
          if inputInfo.any (fun input => input.1 == id.getId.toString) then
            throwErrorAt id s!"duplicate Noctium input '{id.getId}'"
          if outputInfo.any (fun item => item.1 == id.getId.toString) then
            throwErrorAt id s!"tuple input '{id.getId}' conflicts with an earlier output"
          let fieldSourceTypes ← fieldTypes.mapM fun fieldType => do
            if (circuitTupleInputFields? fieldType).isSome then
              throwErrorAt fieldType "ordinary circuit tuple inputs require scalar fields"
            let sourceType ← readCircuitSourceType fieldType _root_.Bool.true _root_.Bool.true
            unless sourceType.type matches .native | .bool | .uint _ do
              throwErrorAt fieldType "ordinary circuit tuple inputs support only Native, Bool and UInt fields"
            pure sourceType
          let tupleType : Types.CompositeType :=
            .tuple (fieldSourceTypes.map fun field => .scalar field.type)
          let checkedLayout ← match Types.checkedExpansion Types.defaultLimits {} tupleType with
            | .ok checked => pure checked
            | .error diagnostic => throwErrorAt ty diagnostic.message
          let paths := Helpers.sourceLeafPaths checkedLayout.value id.getId.toString
          let leafTypes := Helpers.callViewLeafTypes checkedLayout.value
          unless paths.length == fieldSourceTypes.length && leafTypes.length == paths.length do
            throwErrorAt ty "tuple input leaf layout does not match its scalar fields"
          let viewFields := paths.zip leafTypes
          aggregateInputInfo := aggregateInputInfo ++ [{name := id.getId.toString, fields := viewFields}]
          let tupleInputIndex := tupleInputs.length
          let mut aliases : List String := []
          for (fieldSourceType, fieldIndex) in fieldSourceTypes.zipIdx do
            let fieldName := paths[fieldIndex]!
            if inputInfo.any (fun input => input.1 == fieldName) then
              throwErrorAt ty s!"tuple input leaf '{fieldName}' duplicates an earlier circuit input"
            let fieldTy := fieldSourceType.type
            let fieldTyTerm ← tyTerm fieldTy
            inputs := inputs.push (← `({ name := $(stringTerm fieldName), ty := $fieldTyTerm, visibility := $visibility, span := $span : Noctium.Input }))
            inputInfo := inputInfo ++ [(fieldName, fieldTy)]
            if isPublic then publicInputInfo := publicInputInfo ++ [(fieldName, fieldTy)]
            let mut alias := s!"_noctium_tuple_{tupleInputIndex}_{fieldIndex}"
            let mut suffix := 0
            while sourceNames.contains alias || env.any (fun binding => binding.1 == alias) do
              suffix := suffix + 1
              alias := s!"_noctium_tuple_{tupleInputIndex}_{fieldIndex}_{suffix}"
            let reference ← `(@Noctium.Expr.ref $fieldTyTerm $(stringTerm fieldName))
            env := (alias, fieldTy, reference) :: env
            nominalEnv := bindCircuitNominal nominalEnv alias fieldSourceType.nominalUInt
            nominalEnumEnv := bindNominalEnum nominalEnumEnv alias fieldSourceType.nominalEnum
            nominalFieldEnv := (alias, fieldSourceType.nominalField) ::
              nominalFieldEnv.filter (·.1 != alias)
            contractRefEnv := bindContractRef contractRefEnv alias fieldSourceType.contractRef
            if let some nominalUInt := fieldSourceType.nominalUInt then
              nominalUIntInputInfo := nominalUIntInputInfo ++ [(fieldName, nominalUInt)]
            if let some nominalEnum := fieldSourceType.nominalEnum then
              nominalEnumInputInfo := nominalEnumInputInfo ++ [(fieldName, nominalEnum)]
            if let some nominalField := fieldSourceType.nominalField then
              nominalFieldInputInfo := nominalFieldInputInfo ++ [(fieldName, nominalField)]
            if let some interface := fieldSourceType.contractRef then
              contractRefInfo := (fieldName, interface) :: contractRefInfo
            aliases := alias :: aliases
          let inputTyTerm ← tyTerm .native
          let tuplePlaceholder ← `(@Noctium.Expr.ref $inputTyTerm $(stringTerm id.getId.toString))
          env := (id.getId.toString, .native, tuplePlaceholder) :: env
          tupleInputs := tupleInputs ++ [{name := id.getId.toString, aliases := aliases.reverse}]
        else if isNamedType `OfferedCoin ty then
          let coinName := id.getId.toString
          let fields := offeredCoinInputs coinName
          for (fieldName, fieldTy) in fields do
            if inputInfo.any (fun input => input.1 == fieldName) then
              throwErrorAt id s!"duplicate Noctium input '{fieldName}'"
            inputs := inputs.push (← `({ name := $(stringTerm fieldName), ty := $(← tyTerm fieldTy), visibility := $visibility, span := $span : Noctium.Input }))
          inputInfo := inputInfo ++ fields
          if isPublic then publicInputInfo := publicInputInfo ++ fields
          aggregateInputInfo := aggregateInputInfo ++ [{name := coinName, fields}]
          offeredCoins := coinName :: offeredCoins
        else do
          let sourceType ← readCircuitSourceType ty _root_.Bool.true _root_.Bool.true
          let t := sourceType.type
          let tt ← tyTerm t
          let inputName := id.getId.toString
          if inputInfo.any (fun input => input.1 == inputName) then
            throwErrorAt id s!"duplicate Noctium input '{id.getId}'"
          inputs := inputs.push (← `({ name := $(stringTerm inputName), ty := $tt, visibility := $visibility, span := $span : Noctium.Input }))
          env := (inputName, t, ← `(@Noctium.Expr.ref $tt $(stringTerm inputName))) :: env
          nominalEnv := bindCircuitNominal nominalEnv inputName sourceType.nominalUInt
          nominalEnumEnv := bindNominalEnum nominalEnumEnv inputName sourceType.nominalEnum
          nominalFieldEnv := (inputName, sourceType.nominalField) ::
            nominalFieldEnv.filter (·.1 != inputName)
          contractRefEnv := bindContractRef contractRefEnv inputName sourceType.contractRef
          if let some interface := sourceType.contractRef then
            contractRefInfo := (inputName, interface) :: contractRefInfo
          inputInfo := inputInfo ++ [(inputName, t)]
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntInputInfo := nominalUIntInputInfo ++ [(inputName, nominalUInt)]
          if let some nominalEnum := sourceType.nominalEnum then
            nominalEnumInputInfo := nominalEnumInputInfo ++ [(inputName, nominalEnum)]
          if let some nominalField := sourceType.nominalField then
            nominalFieldInputInfo := nominalFieldInputInfo ++ [(inputName, nominalField)]
          if isPublic then publicInputInfo := publicInputInfo ++ [(inputName, t)]
      | `(nlcstmt| let $id:ident : $ty:nltype := $source:nlexpr) =>
        ensureFresh env id
        let sourceType ← readCircuitSourceType ty _root_.Bool.true _root_.Bool.true
        let t := sourceType.type
        let value ← resolveCircuitTupleProjections tupleInputs source
        if let some nominalEnum := sourceType.nominalEnum then
          unless nominalEnumForSourceExpression nominalEnumEnv (readTree value) == some nominalEnum do
            throwErrorAt value "fieldless enum values must retain their declared type identity"
        let checked ← checkedValue
          (circuitScope env nominalEnv nominalFieldEnv contractRefEnv traces)
          contractRefEnv value sourceType
        let value := checked.term
        let isUnsigned := match t with
          | .uint _ => Bool.true
          | _ => Bool.false
        let earlier := env.map fun (_, _, value) => value.raw
        if isUnsigned || !alwaysEvaluates value earlier then
          let check ← match t with
            | .bytes _ => do
              pure (← bindExpression env "$byteRetain" t value [] fun _ =>
                return ((), ← `(Noctium.Expr.bool Bool.true))).2
            | _ => `(Noctium.Expr.eq $value $value)
          constraints := constraints.push (check, ← spanTerm stmt, ← `(Bool.false))
        traces := (id.getId.toString, checked.trace.leaf) :: traces
        env := (id.getId.toString, t, value) :: env
        nominalEnv := bindCircuitNominal nominalEnv id.getId.toString sourceType.nominalUInt
        nominalEnumEnv := bindNominalEnum nominalEnumEnv id.getId.toString sourceType.nominalEnum
        nominalFieldEnv := (id.getId.toString, sourceType.nominalField) ::
          nominalFieldEnv.filter (·.1 != id.getId.toString)
        contractRefEnv := bindContractRef contractRefEnv id.getId.toString sourceType.contractRef
      | `(nlcstmt| assert $value:nlexpr, $message:str) =>
        sites := sites.push (← ruleSite constraints.size stmt.raw message)
        let value ← resolveCircuitTupleProjections tupleInputs value
        let check ← checkedValue
          (circuitScope env nominalEnv nominalFieldEnv contractRefEnv traces)
          contractRefEnv value {type := .bool}
        constraints := constraints.push (check.term, ← spanTerm stmt, ← `(Bool.true))
      | `(nlcstmt| output $id:ident : $ty:nltype := $value:nlexpr) =>
        if outputInfo.any (fun p => p.1 == id.getId.toString) ||
            inputInfo.any (fun p => p.1 == id.getId.toString) ||
            tupleInputs.any (·.name == id.getId.toString) then
          throwErrorAt id "duplicate Noctium output '{id.getId}'"
        let sourceType ← readCircuitSourceType ty _root_.Bool.true _root_.Bool.true
        let t := sourceType.type
        let tt ← tyTerm t
        let value ← authorizeCommitmentOutput value inputInfo publicInputInfo sourceNames
        let value ← resolveCircuitTupleProjections tupleInputs value
        if let some nominalEnum := sourceType.nominalEnum then
          unless nominalEnumForSourceExpression nominalEnumEnv (readTree value) == some nominalEnum do
            throwErrorAt value "fieldless enum values must retain their declared type identity"
        let checked ← checkedValue
          (circuitScope env nominalEnv nominalFieldEnv contractRefEnv traces)
          contractRefEnv value sourceType
        unless checked.trace.leaf matches .raw do
          outputTraces := (id.getId.toString, checked.trace.leaf) :: outputTraces
        let value := checked.term
        let span ← spanTerm stmt
        outputs := outputs.push (← `({ name := $(stringTerm id.getId.toString), ty := $tt, value := $value, span := $span : Noctium.Output }))
        outputInfo := outputInfo ++ [(id.getId.toString, t)]
        if let some nominalUInt := sourceType.nominalUInt then
          nominalUIntOutputInfo := nominalUIntOutputInfo ++ [(id.getId.toString, nominalUInt)]
        if let some nominalEnum := sourceType.nominalEnum then
          nominalEnumOutputInfo := nominalEnumOutputInfo ++ [(id.getId.toString, nominalEnum)]
        if let some nominalField := sourceType.nominalField then
          nominalFieldOutputInfo := nominalFieldOutputInfo ++ [(id.getId.toString, nominalField)]
        if let some interface := sourceType.contractRef then
          contractRefInfo := (id.getId.toString, interface) :: contractRefInfo
      | _ => throwErrorAt stmt "unsupported Noctium circuit statement"
    let span ← spanTerm stx
    let fullName := (← getCurrNamespace) ++ name.getId
    let predicates := constraints.map Prod.fst
    let located ← elaborateSourceChecks name.getId constraints
    elabCommand (← `($[$doc?:docComment]? def $name : Noctium.Circuit := { name := $(stringTerm fullName.toString), inputs := [$inputs,*], outputs := [$outputs,*], constraints := [$predicates,*], span := $span }))
    unsafe checkGeneratedCircuit fullName
    registerRuleSites fullName sites
    registerAssertions fullName none (← sourceAssertions stx)
    modifyEnv fun e => circuitRegistry.addEntry e {
      declName := fullName
      sourceChecks := some located.checks
      inputs := inputInfo
      publicInputs := publicInputInfo
      outputs := outputInfo
      nominalUIntInputs := nominalUIntInputInfo
      nominalUIntOutputs := nominalUIntOutputInfo
      nominalEnumInputs := nominalEnumInputInfo
      nominalEnumOutputs := nominalEnumOutputInfo
      nominalFieldInputs := nominalFieldInputInfo
      nominalFieldOutputs := nominalFieldOutputInfo
      outputTraces
      contractRefBindings := contractRefInfo
      aggregateInputs := aggregateInputInfo
      offeredCoins
    }
  | _ => throwUnsupportedSyntax

end Noctium
