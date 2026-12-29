import Noctium.Helpers.TermTypes

namespace Noctium.Helpers

open Noctium.Helpers.Internal

structure Summary where
  id : DeclarationId
  calls : List DeclarationId
  direct : Effects
  effects : Effects := []
  guarded : Bool := false
  expandedNodes : Nat := 0
  expandedDepth : Nat := 0
  callDepth : Nat := 0
  deriving Repr, Inhabited

/-- Check all body syntax, including statements after a return. Execution still
stops at the first return. Branch syntax will use the same syntax-wide walk. -/
private structure BodyInfo where
  calls : List DeclarationId := []
  effects : Effects := []
  guarded : Bool := false
  returned : Bool := false
  deriving Inhabited

private def checkedCell (program : Program) (span : SourceSpan) (name : String) (ty : Ty)
    (write : Bool) : Except Diagnostic Unit := do
  liftError span (ty.validate Capabilities.source)
  let some state := program.ledger.find? (·.name == name)
    | fail span s!"unknown helper ledger cell '{name}'"
  match state.kind with
  | .cell actual =>
    unless actual == ty do fail span s!"ledger cell '{name}' type mismatch"
    if write && state.sealed then fail span s!"sealed state '{name}' cannot be written"
  | _ => fail span s!"state '{name}' is not a scalar cell"

private def inputNames (program : Program) (target : DeclarationId) : List String :=
  program.exports.filter (·.target == target) |>.flatMap fun entry =>
    entry.inputs.map (·.name) ++ entry.compositeInputs.flatMap fun input =>
      match Types.compileType program.composites input.type with
      | .ok compiled => sourceLeafPaths compiled.checked.value input.name
      | .error _ => [input.name]

private def checkedMap (program : Program) (span : SourceSpan) (name : String)
    (keyTy valueTy : Ty) (write : Bool := false) : Except Diagnostic Unit := do
  liftError span ((LedgerValueType.map keyTy (.scalar valueTy)).validate Capabilities.source)
  let some state := program.ledger.find? (·.name == name)
    | fail span s!"unknown helper ledger map '{name}'"
  unless state.kind == .map keyTy valueTy do
    fail span s!"ledger map '{name}' type mismatch"
  if write && state.sealed then fail span s!"sealed state '{name}' cannot be written"

private def checkBody (limits : Limits) (program : Program) (declaration : Declaration)
    (fuel : Nat) (env : PartialEnvironment) (body : List Statement)
    (locals : List String) (nominals : NominalEnvironment) : Except Diagnostic BodyInfo :=
  match fuel with
  | 0 => resource declaration.span "statement-analysis depth"
  | fuel + 1 => do
    let span := declaration.span
    let mut env := env
    let mut nominals := nominals
    let mut locals := locals
    let mut result : BodyInfo := {}
    for statement in body do
      let info ← match statement with
        | .bind name ty value => do
          validateResultType program span ty
          if locals.contains name then fail span s!"duplicate helper value '{name}'"
          let info ← inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span value (some nominals)
          unless partialSubtype info.ty ty do fail span "helper binding type mismatch"
          if let some nominal := info.nominalUInt then
            unless ty == .scalar (.uint nominal.maximum) do
              fail span "nominal UInt binding requires its declared bound"
          if info.nominalField.isSome && ty != .scalar .native then
            fail span "nominal Field helper binding requires Native"
          env := (name, some ty) :: env
          nominals := {
            nominals with
            uints := (name, info.nominalUInt) :: nominals.uints,
            fields := (name, info.nominalField) :: nominals.fields}
          locals := name :: locals
          pure info
        | .evaluate value => inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span value (some nominals)
        | .assert condition _ => do
          let info ← inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span condition (some nominals)
          unless info.ty == some (.scalar .bool) do fail span "helper assertion requires Bool"
          pure {info with effects := (.assertion :: info.effects).eraseDups}
        | .return value => do
          let info ← match value with
            | some value => inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span value (some nominals)
            | none => pure {ty := some .unit}
          checkNominalUInt span declaration.nominalUIntResult info.nominalUInt
          checkNominalField span declaration.nominalFieldResult info.nominalField
          unless partialSubtype info.ty declaration.result do fail span "helper return type mismatch"
          result := {result with returned := true}
          pure info
        | .branch condition yes no => do
          let condition ← inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span condition (some nominals)
          unless condition.ty == some (.scalar .bool) do fail span "helper condition requires Bool"
          let yes ← checkBody limits program declaration fuel env yes [] nominals
          let no ← checkBody limits program declaration fuel env no [] nominals
          result := {result with returned := result.returned || (yes.returned && no.returned)}
          pure {ty := some .unit, calls := condition.calls ++ yes.calls ++ no.calls, effects := (condition.effects ++ yes.effects ++ no.effects).eraseDups, guarded := true}
        | .forRange index start stop loopBody => do
          discard (validateRangeBounds span index start stop)
          rejectLoopReturns span limits.maxSourceNodes loopBody
          let loopNominals := {nominals with uints := (index, none) :: nominals.uints}
          let loopNominals := {loopNominals with fields := (index, none) :: nominals.fields}
          let bodyInfo ← checkBody limits program declaration fuel
            ((index, some (.scalar .native)) :: env) loopBody [index] loopNominals
          pure {ty := some .unit, calls := bodyInfo.calls, effects := bodyInfo.effects, guarded := bodyInfo.guarded}
        | .stage _ _ type value => do
          if type == .unit then fail span "private stage requires a cell value"
          validateResultType program span type
          let info ← inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span value (some nominals)
          checkNominalUInt span none info.nominalUInt
          checkNominalField span none info.nominalField
          unless partialSubtype info.ty type do fail span "private stage type mismatch"
          pure {info with effects := (.privateState :: info.effects).eraseDups}
        | .readCell state destination ty => do
          checkedCell program span state ty false
          if locals.contains destination || (inputNames program declaration.id).contains destination then
            fail span s!"ledger read destination '{destination}' shadows an existing binding"
          let nominalUInt := program.nominalUIntCells.lookup state
          let nominalField := program.nominalFieldCells.lookup state
          if let some nominal := nominalUInt then
            unless ty == .uint nominal.maximum do fail span "nominal UInt Cell bound mismatch"
          if nominalField.isSome then
            unless ty == .native do fail span "nominal Field Cell type mismatch"
          env := (destination, some (.scalar ty)) :: env
          nominals := {
            nominals with
            uints := (destination, nominalUInt) :: nominals.uints,
            fields := (destination, nominalField) :: nominals.fields}
          locals := destination :: locals
          pure {ty := some .unit, effects := [.ledgerRead]}
        | .writeCell state ty value => do
          checkedCell program span state ty true
          let info ← inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span value (some nominals)
          let expected := program.nominalUIntCells.lookup state
          let expectedField := program.nominalFieldCells.lookup state
          if let some nominal := expected then
            unless ty == .uint nominal.maximum do fail span "nominal UInt Cell bound mismatch"
          if expectedField.isSome then
            unless ty == .native do fail span "nominal Field Cell type mismatch"
          checkNominalUInt span expected info.nominalUInt
          checkNominalField span expectedField info.nominalField
          unless partialSubtype info.ty (.scalar ty) do fail span "ledger cell write type mismatch"
          pure {info with effects := (.ledgerWrite :: info.effects).eraseDups}
        | .readMap state destination keyTy valueTy key
        | .readMember state destination keyTy valueTy key => do
          checkedMap program span state keyTy valueTy
          let nominalMap := program.nominalUIntMaps.lookup state
          let nominalFieldKey := program.nominalFieldMapKeys.lookup state
          let info ← inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span key (some nominals)
          checkNominalUInt span (nominalMap.bind (·.key)) info.nominalUInt
          checkNominalField span nominalFieldKey info.nominalField
          unless partialSubtype info.ty (.scalar keyTy) do fail span "ledger map key type mismatch"
          if locals.contains destination || (inputNames program declaration.id).contains destination then
            fail span s!"ledger read destination '{destination}' shadows an existing binding"
          let resultTy := match statement with
            | .readMember .. => Ty.bool
            | _ => valueTy
          let resultNominal := match statement with
            | .readMember .. => none
            | _ => nominalMap.bind (·.value)
          let resultNominalField := match statement with
            | .readMember .. => none
            | _ => program.nominalFieldMapValues.lookup state
          env := (destination, some (.scalar resultTy)) :: env
          nominals := {
            nominals with
            uints := (destination, resultNominal) :: nominals.uints,
            fields := (destination, resultNominalField) :: nominals.fields}
          locals := destination :: locals
          pure {info with ty := some .unit, effects := (.ledgerRead :: info.effects).eraseDups}
        | .writeMap state keyTy valueTy key value => do
          checkedMap program span state keyTy valueTy true
          let nominalMap := program.nominalUIntMaps.lookup state
          let nominalFieldKey := program.nominalFieldMapKeys.lookup state
          let key ← inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span key (some nominals)
          checkNominalUInt span (nominalMap.bind (·.key)) key.nominalUInt
          checkNominalField span nominalFieldKey key.nominalField
          unless partialSubtype key.ty (.scalar keyTy) do fail span "ledger map key type mismatch"
          let value ← inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span value (some nominals)
          checkNominalUInt span (nominalMap.bind (·.value)) value.nominalUInt
          checkNominalField span (program.nominalFieldMapValues.lookup state) value.nominalField
          unless partialSubtype value.ty (.scalar valueTy) do fail span "ledger map value type mismatch"
          pure (combine (some .unit) [key, value] [.ledgerWrite])
        | .emitEvent kind payload => do
          let info ← inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span payload (some nominals)
          unless partialSubtype info.ty (.scalar (.bytes kind.payloadSize)) do
            fail span "helper ledger event payload type mismatch"
          pure {info with ty := some .unit, effects := (.event :: info.effects).eraseDups}
        | .claimContractCall address entryPointHash commitment => do
          let address ← inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span address (some nominals)
          unless partialSubtype address.ty (.scalar (.bytes 32)) ||
              address.ty == some (.composite (.bytes 32)) do
            fail span "helper contract call claim address must be Bytes32"
          let entryPointHash ← inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span
            entryPointHash (some nominals)
          unless partialSubtype entryPointHash.ty (.scalar (.bytes 32)) ||
              entryPointHash.ty == some (.composite (.bytes 32)) do
            fail span "helper contract call claim entry point hash must be Bytes32"
          let commitment ← inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span
            commitment (some nominals)
          unless partialSubtype commitment.ty (.scalar .native) do
            fail span "helper contract call claim commitment must be Native"
          pure (combine (some .unit) [address, entryPointHash, commitment] [.crossCall])
        | .claimShielded _ digest => do
          let info ← inferPartialTerm limits.maxSourceDepth program declaration.id.scope env span digest (some nominals)
          unless partialSubtype info.ty (.scalar (.bytes 32)) ||
              info.ty == some (.composite (.bytes 32)) do
            fail span "helper shielded claim digest must be Bytes32"
          pure {info with ty := some .unit, effects := (.asset :: info.effects).eraseDups}
      result := {result with
        calls := result.calls ++ info.calls
        effects := (result.effects ++ info.effects).eraseDups
        guarded := result.guarded || info.guarded}
    pure result

def Internal.checkDeclarationWithEnvironmentUnchecked (limits : Limits) (program : Program)
    (declaration : Declaration) (env : PartialEnvironment) : Except Diagnostic Summary := do
  let span := declaration.span
  unless uniqueNames (declaration.parameters.map (·.name)) do fail span "duplicate helper parameter"
  unless env.map (·.1) == declaration.parameters.map (·.name) do
    fail span "partial helper parameter names do not match declaration"
  for (_, ty) in env do
    if let some ty := ty then validateResultType program span ty
  validateResultType program span declaration.result
  unless uniqueNames (declaration.nominalUIntParameters.map (·.1)) do
    fail span "duplicate nominal UInt helper parameter"
  for (parameter, nominal) in declaration.nominalUIntParameters do
    discard (namedUInt span nominal.name nominal.maximum)
    unless env.lookup parameter == some (some (.scalar (.uint nominal.maximum))) do
      fail span "nominal UInt helper parameter requires its declared bound"
  unless uniqueNames (declaration.nominalFieldParameters.map (·.1)) do
    fail span "duplicate nominal Field helper parameter"
  for (parameter, nominal) in declaration.nominalFieldParameters do
    discard (namedNominalField span nominal)
    unless env.lookup parameter == some (some (.scalar .native)) do
      fail span "nominal Field helper parameter requires Native"
  if let some nominal := declaration.nominalUIntResult then
    discard (namedUInt span nominal.name nominal.maximum)
    unless declaration.result == .scalar (.uint nominal.maximum) do
      fail span "nominal UInt helper return requires its declared bound"
  if let some nominal := declaration.nominalFieldResult then
    discard (namedNominalField span nominal)
    unless declaration.result == .scalar .native do
      fail span "nominal Field helper return requires Native"
  let nominals : NominalEnvironment := {
    uints := declaration.nominalUIntParameters.map fun (name, nominal) => (name, some nominal),
    fields := declaration.nominalFieldParameters.map fun (name, nominal) => (name, some nominal)}
  let info ← checkBody limits program declaration limits.maxSourceDepth env declaration.body
    (env.map (·.1)) nominals
  unless info.returned || declaration.result == .unit do fail span "helper fall-through returns unit, incompatible with declared result"
  pure {id := declaration.id, calls := info.calls, direct := info.effects, guarded := info.guarded}

def Internal.checkDeclarationUnchecked (limits : Limits) (program : Program) (declaration : Declaration) :
    Except Diagnostic Summary :=
  checkDeclarationWithEnvironmentUnchecked limits program declaration
    (declaration.parameters.map fun parameter => (parameter.name, some (declaration.parameterType parameter)))

def Internal.reachableDeclarations (limits : Limits) (edges : DeclarationId → List DeclarationId)
    (roots : List DeclarationId) : Except Diagnostic (List DeclarationId) := do
  let mut pending := roots
  let mut visited := []
  for _ in [0:limits.maxAnalysisSteps] do
    let id :: remaining := pending | break
    pending := remaining
    if !visited.contains id then
      visited := id :: visited
      pending := edges id ++ pending
  unless pending.isEmpty do resource {} "source purity analysis steps"
  pure visited

end Noctium.Helpers
