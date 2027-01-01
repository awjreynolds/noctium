import Noctium.Helpers.ProgramAnalysis
import Noctium.Helpers.TermLowering

namespace Noctium.Helpers

open Noctium.Helpers.Internal

/-- Compilation always performs typing, call-graph/purity analysis and DF-00.
No caller-supplied summary or disclosure exemption is accepted. -/
private def compileHostedMode (capabilities : Capabilities) (limits : Limits) (program : Program) (entryName : String)
    (allowGuardedWitnesses : Bool) (recordSteps : Bool := false) : Except Diagnostic HostedCircuit := do
  let program ← prepareProgramWithLimits limits program
  let summaries ← analyzeWithLimits limits program
  for summary in summaries do
    if summary.guarded && summary.effects.contains .witness && !allowGuardedWitnesses then
      fail {} "native helper capability unavailable: witness-dependent guarded control (CF-02)"
    if let some effect := summary.effects.find? fun effect => effect.impure && effect != .witness then
      let declaration ← lookup program summary.id {}
      fail declaration.span s!"native helper capability unavailable: {repr effect}"
  let some entry := program.exports.find? (·.name == entryName) | fail {} "unknown helper entrypoint"
  let declaration ← lookup program entry.target entry.span
  let inputs ← aggregateInputs program entry
  unless uniqueNames (inputs.map (·.name)) do fail entry.span "aggregate input component names collide"
  let inputTypes : TypeEnv := inputs.map fun input => (input.name, input.ty)
  let mut inputConstraints := []
  for input in entry.compositeInputs do
    let compiled ← checkedComposite program input.span input.type
    let leaves := (sourceLeafPaths compiled.checked.value "").map fun path =>
      Expr.ref (aggregateInputName input.name path)
    let checked ← liftError input.span ((Types.checkNativeExpression compiled inputTypes leaves).mapError id)
    inputConstraints := inputConstraints ++ checked.constraints
  let mut values := []
  let mut scalarInputs := entry.inputs
  let mut aggregateInputs := entry.compositeInputs
  for parameter in declaration.parameters do
    match declaration.parameterType parameter with
    | .composite type =>
      let some input := aggregateInputs.head?
        | fail entry.span s!"missing composite helper input '{parameter.name}'"
      aggregateInputs := aggregateInputs.drop 1
      unless input.type == type do fail input.span "helper composite input identity mismatch"
      let compiled ← checkedComposite program input.span type
      let leaves := (sourceLeafPaths compiled.checked.value "").map fun path =>
        ⟨.native, Expr.ref (aggregateInputName input.name path)⟩
      values := values ++ [aggregateValue type leaves]
    | .unit =>
      let some input := aggregateInputs.head?
        | fail entry.span s!"missing Unit helper input '{parameter.name}'"
      aggregateInputs := aggregateInputs.drop 1
      unless input.type == .unit do fail input.span "helper Unit input type mismatch"
      values := values ++ [unitValue]
    | .scalar _ =>
      let some input := scalarInputs.head?
        | fail entry.span s!"missing scalar helper input '{parameter.name}'"
      scalarInputs := scalarInputs.drop 1
      values := values ++ [scalarValue (ty := input.ty) (Expr.ref input.name)]
  unless scalarInputs.isEmpty && aggregateInputs.isEmpty do
    fail entry.span "helper entrypoint input signature mismatch"
  let returns ← scalarReturnLayout program declaration entry.scalarReturnBindings
  let (body, lowering) ← lowerFitting (lowerCall program declaration values entry.span returns)
    {reserved := inputs.map (·.name), types := inputTypes,
      scalarOutputs := entry.scalarReturnBindings, allowGuardedWitnesses, recordSteps, remaining := limits.maxExecutionSteps}
  let inputs := inputs ++ lowering.witnessInputs
  let outputName := ((List.range (inputs.length + 1)).map fun n =>
    if n == 0 then "result" else s!"result{n}").find?
      (fun name => !(inputs.map (·.name)).contains name) |>.getD "result"
  let outputValues ← if !returns.isEmpty then do
      unless body.components.length == returns.length do fail entry.span "scalar output count mismatch"
      pure ((returns.map (·.1)).zip body.components)
    else match declaration.result with
    | .unit => pure []
    | .scalar _ => pure [(outputName, body.scalar)]
    | .composite type => do
      let compiled ← checkedComposite program entry.span type
      unless body.components.length == compiled.checked.expandedLeaves do
        fail entry.span "aggregate helper result leaf count mismatch"
      let paths := sourceLeafPaths compiled.checked.value ""
      pure ((paths.zip body.components).map fun (path, component) =>
        (aggregateInputName outputName path, component))
  let outputs := outputValues.map fun (name, component) => {
    name, ty := component.ty, value := component.value, span := entry.span : Output}
  let mut outputConstraints := []
  if let .composite type := declaration.result then
    if returns.isEmpty then
      let compiled ← checkedComposite program entry.span type
      unless body.components.length == compiled.checked.expandedLeaves do
        fail entry.span "aggregate helper result leaf count mismatch"
      let leaves ← body.components.mapM (nativeAggregateField entry.span)
      let checked ← liftError entry.span ((Types.checkNativeExpression compiled lowering.types leaves).mapError id)
      outputConstraints := checked.constraints
  let circuit : Circuit := {
    name := entry.name, inputs, outputs, span := entry.span
    privateOrigins := lowering.privateOrigins
    constraints := inputConstraints ++ lowering.witnessConstraints ++ body.constraints ++ outputConstraints ++
      (if outputValues.isEmpty then
        match body.scalar with
        | ⟨.bool, value⟩ => unitConstraints value
        | ⟨_, value⟩ => [.letE "$unit" value (.bool true)]
      else [])
  }
  circuit.validate capabilities
  Disclosure.circuit circuit
  let ruleEnd := match declaration.result with
    | .unit => circuit.constraints.length
    | .scalar _ | .composite _ => circuit.constraints.length - outputConstraints.length
  let rules := body.ruleTails.filterMap fun (tail, message, span) => do
    guard (tail < ruleEnd)
    return (ruleEnd - tail - 1, message, span)
  pure {
    circuit
    calls := lowering.witnessCalls
    sourceChecks := lowering.sourceChecks.reverse
    steps := lowering.reversedSteps.reverse
    rules}

def witnessSteps (program : Program) (entryName : String) : Except Diagnostic (List WitnessStep) := do
  return (← compileHostedMode Capabilities.crypto {} program entryName true true).steps

def compileHostedWithLimits (limits : Limits) (program : Program) (entryName : String) :
    Except Diagnostic HostedCircuit := compileHostedMode Capabilities.crypto limits program entryName false

def compileHostedWithCapabilities (capabilities : Capabilities) (limits : Limits)
    (program : Program) (entryName : String) : Except Diagnostic HostedCircuit :=
  compileHostedMode capabilities limits program entryName false

/-- Witness artifacts opt in to guarded typed provider calls. Ordinary helper
compilation keeps rejecting witness-dependent control. -/
def compileHostedWitnessWithLimits (limits : Limits) (program : Program) (entryName : String) :
    Except Diagnostic HostedCircuit := compileHostedMode Capabilities.crypto limits program entryName true

def compileWithLimits (limits : Limits) (program : Program) (entryName : String) : Except Diagnostic Circuit :=
  (compileHostedWithLimits limits program entryName).map (·.circuit)

def compileWithCapabilities (capabilities : Capabilities) (limits : Limits)
    (program : Program) (entryName : String) : Except Diagnostic Circuit :=
  (compileHostedWithCapabilities capabilities limits program entryName).map (·.circuit)

def compile (program : Program) (entryName : String) : Except Diagnostic Circuit :=
  compileWithLimits {} program entryName

structure HostedEntrypoint where
  entrypoint : Entrypoint
  calls : List WitnessCallBinding
  deriving Repr

private def compileEntrypointForState (capabilities : Capabilities) (allowWitnesses : Bool) (limits : Limits) (program : Program)
    (entryName : String) (ledger : List StateDecl) (constructorOnly := false) :
    Except Diagnostic HostedEntrypoint := do
  let program ← prepareProgramWithLimits limits program
  let summaries ← analyzeWithLimits limits program
  for summary in summaries do
    for effect in summary.effects do
      unless effect == .assertion || effect == .fallibleCast ||
          effect == .ledgerRead || effect == .ledgerWrite || effect == .event || effect == .asset ||
          effect == .crossCall ||
          (allowWitnesses && effect == .witness) do
        let declaration ← lookup program summary.id {}
        fail declaration.span s!"native ledger helper capability unavailable: {repr effect}"
  let some exported := program.exports.find? (·.name == entryName)
    | fail {} "unknown helper entrypoint"
  if constructorOnly then
    let some summary := summaries.find? (·.id == exported.target)
      | fail exported.span "missing constructor helper effect summary"
    -- A constructor has no constraint relation for an assertion or an
    -- unused fallible cast. Check the entire reachable body before lowering.
    unless summary.effects.all (· == .ledgerWrite) do
      fail exported.span "constructor helper supports only total expressions and ledger writes"
  let declaration ← lookup program exported.target exported.span
  let inputs ← aggregateInputs program exported
  unless uniqueNames (inputs.map (·.name)) do fail exported.span "aggregate input component names collide"
  let inputTypes : TypeEnv := inputs.map fun input => (input.name, input.ty)
  let mut inputConstraints := []
  for input in exported.compositeInputs do
    let compiled ← checkedComposite program input.span input.type
    let leaves := (sourceLeafPaths compiled.checked.value "").map fun path =>
      Expr.ref (aggregateInputName input.name path)
    let checked ← liftError input.span ((Types.checkNativeExpression compiled inputTypes leaves).mapError id)
    inputConstraints := inputConstraints ++ checked.constraints
  let mut values := []
  let mut scalarInputs := exported.inputs
  let mut aggregateInputs := exported.compositeInputs
  for parameter in declaration.parameters do
    match declaration.parameterType parameter with
    | .composite type => do
      let some input := aggregateInputs.head?
        | fail exported.span s!"missing composite helper input '{parameter.name}'"
      aggregateInputs := aggregateInputs.drop 1
      unless input.type == type do fail input.span "helper composite input identity mismatch"
      let compiled ← checkedComposite program input.span type
      let leaves := (sourceLeafPaths compiled.checked.value "").map fun path =>
        ⟨.native, Expr.ref (aggregateInputName input.name path)⟩
      values := values ++ [aggregateValue type leaves]
    | .unit => do
      let some input := aggregateInputs.head?
        | fail exported.span s!"missing Unit helper input '{parameter.name}'"
      aggregateInputs := aggregateInputs.drop 1
      unless input.type == .unit do fail input.span "helper Unit input type mismatch"
      values := values ++ [unitValue]
    | .scalar _ => do
      let some input := scalarInputs.head?
        | fail exported.span s!"missing scalar helper input '{parameter.name}'"
      scalarInputs := scalarInputs.drop 1
      values := values ++ [scalarValue (ty := input.ty) (Expr.ref input.name)]
  unless scalarInputs.isEmpty && aggregateInputs.isEmpty do
    fail exported.span "helper entrypoint input signature mismatch"
  let initial : LowerState := {
    reserved := inputs.map (·.name), types := inputTypes, ledgerMode := true,
    allowGuardedWitnesses := allowWitnesses,
    remaining := limits.maxExecutionSteps}
  let action : LowerM Lowered := do
    appendLedgerConstraints exported.span inputConstraints
    lowerCall program declaration values exported.span
  let (body, lowering) ← lowerFitting action initial
  unless allowWitnesses || (lowering.witnessInputs.isEmpty && lowering.witnessCalls.isEmpty) do
    fail exported.span "native ledger helper witness scheduling is unavailable"
  let readNames := lowering.ledgerEffects.filterMap fun
    | .readCell _ destination _ => some destination
    | .readMap _ destination _ _ _ | .readMember _ destination _ _ _ => some destination
    | _ => none
  let compositeReturnInfo ← match declaration.result with
    | .composite type => do
      let compiled ← checkedComposite program exported.span type
      discard (Types.schemaJson compiled |>.mapError fun message =>
        {span := exported.span, message})
      unless uniqueNames (exported.packedByteReturnPaths.map (String.intercalate ".")) do
        fail exported.span "duplicate packed byte return path"
      let packed ← exported.packedByteReturnPaths.mapM fun path => do
        let some (offset, length) := compiled.checked.value.byteRangeAtFieldPath path
          | fail exported.span s!"packed return path '{String.intercalate "." path}' is not a fixed-byte field"
        if length == 0 then fail exported.span "empty byte return fields do not need packing"
        pure (offset, length, fabReturnChunkWidths length)
      pure (some (type, compiled, packed))
    | _ => do
      unless exported.packedByteReturnPaths.isEmpty do
        fail exported.span "packed byte return paths require a composite result"
      pure none
  let physicalReturnCount := match compositeReturnInfo with
    | some (_, compiled, packed) =>
      compiled.checked.expandedLeaves - packed.foldl
        (fun reduction (_, length, widths) => reduction + length - widths.length) 0
    | none => 1
  if physicalReturnCount > maxEntrypointReturnFields then
    fail exported.span "entrypoint return field limit exceeded"
  let reservedOutputNames := (inputs ++ lowering.witnessInputs).map (·.name) ++ readNames
  let physicalNames (base : String) := match compositeReturnInfo with
    | some _ => (List.range physicalReturnCount).map fun index => s!"{base}_{index}"
    | none => [base]
  let outputName := ((List.range (reservedOutputNames.length + 1)).map fun index =>
    if index == 0 then "result" else s!"result{index}").find?
      (fun name => !reservedOutputNames.contains name &&
        (physicalNames name).all (!reservedOutputNames.contains ·)) |>.getD "result_fresh"
  let returnData ← match declaration.result with
    | .unit => pure (([] : List Output), ([] : List ReturnView))
    | .scalar ty => do
      let value ← typedExpr exported.span ty body
      pure ([{name := outputName, ty := ty, value := value, span := exported.span}],
        ([] : List ReturnView))
    | .composite type => do
      let some (_, compiled, packed) := compositeReturnInfo
        | fail exported.span "composite return layout was not checked"
      let expectedCount := compiled.checked.expandedLeaves
      let returnComponents := components body
      unless returnComponents.length == expectedCount do
        fail exported.span "composite return leaf count mismatch"
      let mut outputs : List Output := []
      let mut fields : List String := []
      let mut packedFields : List PackedBytesReturnField := []
      let mut logicalOffset := 0
      while logicalOffset < returnComponents.length do
        if let some (_, length, widths) := packed.find? (fun (offset, _, _) => offset == logicalOffset) then
          let chunks ← (packedReturnByteChunks (returnComponents.drop logicalOffset |>.take length) widths)
            |>.mapError fun message => {span := exported.span, message}
          let chunkFields := (List.range chunks.length).map fun index =>
            s!"{outputName}_{outputs.length + index}"
          for (value, name) in chunks.zip chunkFields do
            outputs := outputs ++ [{name, ty := .native, value, span := exported.span}]
            fields := fields ++ [name]
          packedFields := packedFields ++ [{
            leafOffset := logicalOffset
            byteLength := length
            fields := chunkFields
            chunkWidths := widths}]
          logicalOffset := logicalOffset + length
        else
          let some component := returnComponents[logicalOffset]?
            | fail exported.span "composite return leaf is missing"
          let name := s!"{outputName}_{outputs.length}"
          let value ← normalizeAggregateField exported.span component
          outputs := outputs ++ [{name, ty := value.ty, value := value.value, span := exported.span}]
          fields := fields ++ [name]
          logicalOffset := logicalOffset + 1
      let view : ReturnView := {
        name := outputName
        environment := program.composites
        type := type
        fields := fields
        packedBytesFields := packedFields}
      pure (outputs, [view])
  let returns := returnData.1
  let returnViews := returnData.2
  let circuit : Circuit := {
    name := exported.name, inputs := inputs ++ lowering.witnessInputs, outputs := [],
    constraints := if allowWitnesses then lowering.witnessConstraints else [], span := exported.span,
    privateOrigins := lowering.privateOrigins}
  let result : Entrypoint := {
    name := exported.name, circuit, effects := lowering.ledgerEffects, returns, returnViews,
    span := exported.span, effectSpans := lowering.ledgerSpans,
    effectGuards := lowering.ledgerGuards}
  let capabilities := {capabilities with stateMaps := true}
  match result.validate capabilities ledger with
  | .error diagnostic => .error diagnostic
  | .ok _ => pure ()
  match Disclosure.entrypoint result with
  | .error diagnostic => .error diagnostic
  | .ok _ => pure ()
  pure {entrypoint := result, calls := lowering.witnessCalls}

def compileEntrypointWithLimits (limits : Limits) (program : Program) (entryName : String) :
    Except Diagnostic Entrypoint :=
  (compileEntrypointForState Capabilities.crypto false limits program entryName program.ledger).map (·.entrypoint)

def compileEntrypointWithCapabilities (capabilities : Capabilities) (limits : Limits)
    (program : Program) (entryName : String) : Except Diagnostic Entrypoint :=
  (compileEntrypointForState capabilities false limits program entryName program.ledger).map (·.entrypoint)

def compileEntrypoint (program : Program) (entryName : String) : Except Diagnostic Entrypoint :=
  compileEntrypointWithLimits {} program entryName

private def checkBoundLedger (program : Program) (ledger : List StateDecl) :
    Except Diagnostic Unit := do
  checkLedgerSchema {} ledger
  for declared in program.ledger do
    let some actual := ledger.find? (·.name == declared.name)
      | fail declared.span s!"source ledger state '{declared.name}' is absent from its contract"
    unless actual.kind == declared.kind && actual.sealed == declared.sealed do
      fail declared.span s!"source ledger state '{declared.name}' does not match its contract declaration"

private def writableHelperState (ledger : List StateDecl) : List StateDecl :=
  ledger.map fun state => match state.kind with
    | .cell .. | .map .. => {state with sealed := false}
    | _ => state

/-- Select a callable root before applying the seal. An unrelated constructor
may share its source program. Resolve edges on the original statements so a
false branch or empty loop still contributes every possible write. -/
def bindLedgerEntrypoint (limits : Limits) (program : Program)
    (entryName : String) (ledger : List StateDecl) : Except Diagnostic Program := do
  checkBoundLedger program ledger
  let program := {program with ledger}
  let typed := {program with ledger := writableHelperState ledger}
  -- Validate the entire program, including duplicate and overloaded identities,
  -- before pruning. The selected code is checked again with the original seals.
  discard (analyzeWithLimits limits typed)
  let some root := program.exports.find? (·.name == entryName)
    | fail {} "unknown helper entrypoint"
  let summaries ← typed.declarations.mapM (checkDeclarationUnchecked limits typed)
  let reachable ← reachableDeclarations limits
    (fun id => ((summaries.find? (·.id == id)).map (·.calls)).getD []) [root.target]
  return {program with
    declarations := program.declarations.filter (reachable.contains ·.id)
    exports := [root]}

private def compileBoundEntrypointForWithLimits (capabilities : Capabilities) (allowWitnesses : Bool) (limits : Limits)
    (program : Program) (entryName : String) (ledger : List StateDecl) :
    Except Diagnostic HostedEntrypoint := do
  let program ← bindLedgerEntrypoint limits program entryName ledger
  compileEntrypointForState capabilities allowWitnesses limits program entryName ledger

/-- Compile source ledger effects with their ordered typed provider calls. -/
def compileHostedEntrypointForWithLimits (limits : Limits) (program : Program)
    (entryName : String) (ledger : List StateDecl) : Except Diagnostic HostedEntrypoint :=
  compileBoundEntrypointForWithLimits Capabilities.crypto true limits program entryName ledger

def compileHostedEntrypointForWithCapabilities (capabilities : Capabilities) (limits : Limits)
    (program : Program) (entryName : String) (ledger : List StateDecl) :
    Except Diagnostic HostedEntrypoint :=
  compileBoundEntrypointForWithLimits capabilities true limits program entryName ledger

/-- Compile source cell declarations against the owning contract's schema. -/
def compileEntrypointForWithLimits (limits : Limits) (program : Program)
    (entryName : String) (ledger : List StateDecl) : Except Diagnostic Entrypoint :=
  (compileBoundEntrypointForWithLimits Capabilities.crypto false limits program entryName ledger).map (·.entrypoint)

def compileEntrypointForWithCapabilities (capabilities : Capabilities) (limits : Limits)
    (program : Program) (entryName : String) (ledger : List StateDecl) :
    Except Diagnostic Entrypoint :=
  (compileBoundEntrypointForWithLimits capabilities false limits program entryName ledger).map (·.entrypoint)

/-- Bind source cell declarations to the owning contract's authoritative state
schema before compiling source reads and writes. -/
def compileEntrypointFor (program : Program) (entryName : String) (ledger : List StateDecl) :
    Except Diagnostic Entrypoint :=
  compileEntrypointForWithLimits {} program entryName ledger

/-- A constructor invokes a Unit helper once, before the initialized state
becomes visible. Check the original declaration identities and seals first.
Only this lowering sees a writable view. No callable entrypoint is returned. -/
def compileConstructorWithCapabilities (capabilities : Capabilities) (program : Program) (entryName : String) (ledger : List StateDecl)
    (moduleEffects : List Effect := []) (moduleGuards : List (Option (Expr .bool)) := []) :
    Except Diagnostic Constructor := do
  checkBoundLedger program ledger
  let some root := program.exports.find? (·.name == entryName)
    | fail {} "unknown constructor helper"
  let declaration ← lookup program root.target root.span
  unless declaration.result == .unit do fail root.span "constructor helper must return Unit"
  unless root.compositeInputs.isEmpty && root.inputs.all (·.visibility == .public) do
    fail root.span "constructor helper requires public scalar inputs"
  let writable := writableHelperState ledger
  let compiled ← compileEntrypointForState capabilities false {} {program with ledger := writable} entryName writable
    (constructorOnly := true)
  let entry := compiled.entrypoint
  unless entry.circuit.constraints.isEmpty && entry.circuit.outputs.isEmpty &&
      entry.returns.isEmpty && entry.returnViews.isEmpty do
    fail root.span "constructor helper produced unexpected constraints or outputs"
  let parameters := root.inputs.map fun input =>
    {name := input.name, type := .scalar input.ty : ConstructorParameter}
  let mut initializers := []
  let mut actions := []
  unless moduleGuards.isEmpty || moduleGuards.length == moduleEffects.length do
    fail root.span "constructor helper guard count mismatch"
  for (effect, index) in (entry.effects ++ moduleEffects).zipIdx do
    let guard := if index < entry.effects.length then entry.effectGuardAt index
      else (moduleGuards[index - entry.effects.length]?).getD none
    match effect with
    | .writeCell state ty value =>
      unless actions.isEmpty do fail root.span "constructor Cell writes must precede Map actions"
      if guard.isSome then fail root.span "constructor cell initialization must be unconditional"
      initializers := {state, type := .scalar ty, value := .scalar value : ConstructorInitializer} ::
        initializers
    | .writeMap state keyTy valueType key value =>
      actions := ConstructorAction.mapInsert {state, key := .mk keyTy key, valueType, value, guard} ::
        actions
    | _ => fail root.span "constructor helpers support scalar Cell and Map writes"
  return {parameters, initializers := initializers.reverse, actions := actions.reverse}

def compileConstructor (program : Program) (entryName : String) (ledger : List StateDecl)
    (moduleEffects : List Effect := []) (moduleGuards : List (Option (Expr .bool)) := []) :
    Except Diagnostic Constructor :=
  compileConstructorWithCapabilities Capabilities.crypto program entryName ledger moduleEffects moduleGuards

end Noctium.Helpers
