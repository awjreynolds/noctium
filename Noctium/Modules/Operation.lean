import Noctium.Helpers
import Noctium.Modules.Instance

namespace Noctium.Modules

open Noctium.Modules.Internal

inductive StateInputCheck where
  | scalar (name : String) (type : Ty) (span : SourceSpan) (stateKind : String)
  | record (view : CallInputView) (layout : String) (span : SourceSpan) (stateKind : String)
  deriving Repr

private def StateInputCheck.name : StateInputCheck → String
  | .scalar name .. => name
  | .record view .. => view.name

structure ResolvedEntrypoint where
  name : String
  identity : MemberIdentity
  circuit : MemberIdentity
  effects : List Effect
  effectGuards : List (Option (Expr .bool)) := []
  returns : List Output := []
  returnViews : List ReturnView := []
  callInputs : List String := []
  callInputViews : List CallInputView := []
  stateInputChecks : List StateInputCheck := []
  stateIdentities : List MemberIdentity
  span : SourceSpan
  effectSpans : List SourceSpan
  deriving Repr

def Internal.resolveContractState (expansion : Expansion) (moduleInstance : ModuleInstance)
    (span : SourceSpan) (target : StateTarget) :
    Except Diagnostic (MemberIdentity × String × StateKind) := do
  let identity ← resolveStateTargetInModule span moduleInstance.key
    moduleInstance.members moduleInstance.imports target
  unless identity.kind == .state do
    fail span "module target is not a state member"
  let some fieldName := expansion.stateFieldName identity
    | fail span "module state target has no canonical ledger field"
  let some member := expansion.findMember identity
    | fail span "module state declaration identity is missing"
  let some kind := member.stateKind?
    | fail span s!"state member '{member.name}' has no declared type"
  pure (identity, fieldName, kind)

def Internal.orderRecordFields (span : SourceSpan) (fields : List (String × Ty))
    (values : List (String × α)) : Except Diagnostic (List (Ty × α)) := do
  unless values.length == fields.length && uniqueStrings (values.map Prod.fst) do
    fail span "module record Cell requires exactly one value per field"
  fields.mapM fun (name, ty) => do
    let some value := values.lookup name
      | fail span s!"module record Cell is missing field '{name}'"
    pure (ty, value)

private def recordCellType (span : SourceSpan) (kind : StateKind) :
    Except Diagnostic (Types.CompositeEnv × Types.CompositeType) :=
  match kind with
  | .tree (.composite environment type) => pure (environment, type)
  | _ => fail span "module effect requires a checked root record Cell"

private def recordCellReadFields (span : SourceSpan) (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except Diagnostic (List (String × Ty)) :=
  match LedgerValueType.cellRecordFields environment type with
  | .ok fields => pure fields
  | .error message => fail span message

private def recordCellDestinations (destination : String) (fields : List (String × Ty)) :
    List (String × Ty) :=
  fields.map fun (name, ty) => (s!"{destination}_{name}", ty)

private def decodeRecordInputField : (ty : Ty) → List (Expr .native) → Except String (Expr ty)
  | .native, [value] => pure value
  | .bool, [value] => pure (.cast .bool value)
  | .uint maximum, [value] => pure (.cast (.uint maximum) value)
  | .bytes length, octets => Helpers.fixedBytesFromOctets length octets
  | .jubjubPoint, [x, y] => pure (.jubjubFromCoordinates x y)
  | _, _ => throw "module record input field has an unsupported layout"

private def lowerRecordInput (span : SourceSpan) (environment : Types.CompositeEnv)
    (type : Types.CompositeType) (fields : List (String × Ty))
    (stateKind name : String) (disclosed : Bool) :
    Except Diagnostic (List LedgerFieldExpr × StateInputCheck) := do
  let checked ← (Types.checkedExpansion Types.defaultLimits environment type span).mapError
    fun diagnostic => {span, message := diagnostic.message}
  let .structure _ members := checked.value
    | fail span s!"module record {stateKind} input requires a named structure"
  let names := Helpers.sourceLeafPaths checked.value name
  let leafTypes := Helpers.callViewLeafTypes checked.value
  let release (ty : Ty) (value : Expr ty) : LedgerFieldExpr :=
    .mk ty (if disclosed then .disclose span value else value)
  let values ← if fields.all (·.2 == .native) then do
    unless fields.length == names.length do fail span "module Native record input leaf count mismatch"
    pure (names.map fun leaf => release .native (.ref leaf))
  else do
    unless members.map Prod.fst == fields.map Prod.fst do
      fail span "module typed record layout does not match its ledger fields"
    (fields.zip members).mapM fun ((field, ty), (_, memberLayout)) => do
      let leaves := (Helpers.sourceLeafPaths memberLayout s!"{name}.{field}").map Expr.ref
      let value ← (decodeRecordInputField ty leaves).mapError fun message => {span, message}
      pure (release ty value)
  let view : CallInputView := {name, fields := names.zip leafTypes}
  pure (values, .record view (Types.CompositeType.fingerprint environment type) span stateKind)

private def resolveModuleRecordMapKey (span : SourceSpan)
    (environment : Types.CompositeEnv) (type : Types.CompositeType) (key : ModuleMapKey)
    (stateKind : String) : Except Diagnostic (List LedgerFieldExpr × List StateInputCheck) := do
  match key with
  | .argument name disclosed => do
    let fields ← (LedgerValueType.ledgerRecordFields environment type).mapError fun message =>
      {span, message}
    let (values, check) ← lowerRecordInput span environment type fields stateKind name disclosed
    pure (values, [check])
  | .mk .. => fail span s!"module record {stateKind} keys require a named aggregate argument"

private def resolveModuleMapKey (span : SourceSpan) (keyType : Ty) (key : ModuleMapKey)
    (stateKind : String) : Except Diagnostic (PathKey × List StateInputCheck) := do
  match key with
  | .mk actualType value => do
    unless actualType == keyType do fail span "module Map key type mismatch"
    pure (.mk actualType value, [])
  | .argument name disclosed => do
    validText span name
    match keyType with
    | .bytes length => do
      let environment : Types.CompositeEnv := {}
      let type : Types.CompositeType := .bytes length
      let checked ← (Types.checkedExpansion Types.defaultLimits environment type span).mapError
        fun diagnostic => {span, message := diagnostic.message}
      let leafNames := Helpers.sourceLeafPaths checked.value name
      let octets : List (Expr .native) := leafNames.map Expr.ref
      let bytes ← (Helpers.fixedBytesFromOctets length octets).mapError fun message =>
        {span, message}
      let value : Expr (.bytes length) :=
        if disclosed then Expr.disclose span bytes else bytes
      let view : CallInputView := {
        name
        fields := leafNames.zip (Helpers.callViewLeafTypes checked.value)
      }
      pure (.mk (.bytes length) value, [
        .record view (Types.CompositeType.fingerprint environment type) span stateKind
      ])
    | _ => do
      let source : Expr keyType := .ref name
      let value : Expr keyType := if disclosed then Expr.disclose span source else source
      pure (.mk keyType value, [.scalar name keyType span stateKind])

private def resolveContractEffect (expansion : Expansion) (moduleInstance : ModuleInstance)
    (effectSpec : ModuleEffectSpec) :
    Except Diagnostic (Effect × List MemberIdentity × List StateInputCheck) := do
  let resolveState := resolveContractState expansion moduleInstance effectSpec.span
  match effectSpec.effect with
  | .readCell target destination ty => do
    let (identity, fieldName, _) ← resolveState target
    pure (.readCell fieldName destination ty, [identity], [])
  | .readRecordCell target destination => do
    let (identity, fieldName, kind) ← resolveState target
    let (environment, type) ← recordCellType effectSpec.span kind
    let fields ← recordCellReadFields effectSpec.span environment type
    pure (.readCompositePath fieldName destination [] type (recordCellDestinations destination fields),
      [identity], [])
  | .readMap target destination keyTy valueTy key => do
    let (identity, fieldName, _) ← resolveState target
    pure (.readMap fieldName destination keyTy valueTy key, [identity], [])
  | .require condition => pure (.require condition, [], [])
  | .writeCell target ty value => do
    let (identity, fieldName, _) ← resolveState target
    pure (.writeCell fieldName ty value, [identity], [])
  | .writeCellOutput target outputName => do
    let (identity, fieldName, kind) ← resolveState target
    match kind with
    | .cell ty => pure (.writeCell fieldName ty (.ref outputName), [identity], [])
    | .opaqueString => fail effectSpec.span "module output write does not support opaque string state"
    | _ => fail effectSpec.span "module output write requires a cell state"
  | .writeRecordCell target values => do
    let (identity, fieldName, kind) ← resolveState target
    let (environment, type) ← recordCellType effectSpec.span kind
    let fields ← match LedgerValueType.cellRecordFields environment type with
      | .ok fields => pure fields
      | .error message => fail effectSpec.span message
    let ordered ← orderRecordFields effectSpec.span fields values
    for (ty, value) in ordered do
      unless ty == value.ty do fail effectSpec.span "module record Cell write field type mismatch"
    pure (.writeCompositePath fieldName [] type (ordered.map Prod.snd), [identity], [])
  | .writeCellInput target name disclosed => do
    let (identity, fieldName, kind) ← resolveState target
    match kind with
    | .cell .opaqueBytes | .cell .opaqueString =>
      fail effectSpec.span "opaque module Cell writes require an explicit typed effect"
    | .cell ty =>
      let source : Expr ty := .ref name
      let value := if disclosed then Expr.disclose effectSpec.span source else source
      pure (.writeCell fieldName ty value, [identity], [.scalar name ty effectSpec.span "Cell"])
    | .tree (.composite environment type) => do
      let fields ← (LedgerValueType.cellRecordFields environment type).mapError fun message =>
        {span := effectSpec.span, message}
      let (values, layout) ← lowerRecordInput effectSpec.span environment type fields "Cell" name disclosed
      pure (.writeCompositePath fieldName [] type values, [identity], [layout])
    | _ => fail effectSpec.span "module input write requires a root Cell"
  | .writeMapInput target key name disclosed => do
    let (identity, fieldName, kind) ← resolveState target
    match kind with
    | .map expectedKeyTy valueTy => do
      let (pathKey, keyChecks) ← resolveModuleMapKey effectSpec.span expectedKeyTy key "Map key"
      let .mk keyTy keyValue := pathKey
      let source : Expr valueTy := .ref name
      let value := if disclosed then Expr.disclose effectSpec.span source else source
      pure (.writeMap fieldName keyTy valueTy keyValue value, [identity],
        keyChecks ++ [.scalar name valueTy effectSpec.span "Map"])
    | .tree (.map keyTy (.composite environment type)) => do
      let (pathKey, keyChecks) ← resolveModuleMapKey effectSpec.span keyTy key "Map key"
      let fields ← (LedgerValueType.ledgerRecordFields environment type).mapError fun message =>
        {span := effectSpec.span, message}
      let (values, layout) ← lowerRecordInput effectSpec.span environment type fields "Map" name disclosed
      pure (.writeCompositePath fieldName [pathKey] type values, [identity], keyChecks ++ [layout])
    | .tree (.recordMapKey keyEnvironment keyType valueTy) => do
      let (keyValues, keyChecks) ← resolveModuleRecordMapKey effectSpec.span
        keyEnvironment keyType key "Map key"
      let source : Expr valueTy := .ref name
      let value := if disclosed then Expr.disclose effectSpec.span source else source
      pure (.writeRecordMap fieldName keyValues valueTy value [], [identity],
        keyChecks ++ [.scalar name valueTy effectSpec.span "Map"])
    | .tree (.recordMapComposite keyEnvironment keyType valueEnvironment valueType) => do
      let (keyValues, keyChecks) ← resolveModuleRecordMapKey effectSpec.span
        keyEnvironment keyType key "Map key"
      let fields ← (LedgerValueType.ledgerRecordFields valueEnvironment valueType).mapError
        fun message => {span := effectSpec.span, message}
      let (valueValues, valueCheck) ← lowerRecordInput effectSpec.span valueEnvironment
        valueType fields "Map" name disclosed
      pure (.writeRecordMapComposite fieldName valueType keyValues valueValues [], [identity],
        keyChecks ++ [valueCheck])
    | _ => fail effectSpec.span "module input write requires a root Map"
  | .writeMap target keyTy valueTy key value => do
    let (identity, fieldName, _) ← resolveState target
    pure (.writeMap fieldName keyTy valueTy key value, [identity], [])
  | .requireAbsent target keyTy key => do
    let (identity, fieldName, _) ← resolveState target
    pure (.requireAbsent fieldName keyTy key, [identity], [])

private def resolveOpaqueCellHashReturn (expansion : Expansion)
    (moduleInstance : ModuleInstance) (returned : OpaqueCellHashReturn) :
    Except Diagnostic (Output × Effect × MemberIdentity) := do
  let identity ← resolveStateTargetInModule returned.span moduleInstance.key
    moduleInstance.members moduleInstance.imports returned.state
  unless identity.kind == .state do
    fail returned.span "module hash return target is not a state member"
  let some fieldName := expansion.stateFieldName identity
    | fail returned.span "module hash return target has no canonical ledger field"
  let some member := expansion.findMember identity
    | fail returned.span "module hash return state declaration identity is missing"
  let some (.cell ty) := member.stateKind?
    | fail returned.span "module hash return requires an opaque root Cell"
  let destination := s!"moduleHashValue_{returned.name}"
  let projection : Expr .native ← match ty with
    | .opaqueBytes => pure (.opaqueBytesProjection (.ref destination))
    | .opaqueString => pure (.opaqueStringProjection (.ref destination))
    | _ => fail returned.span "module hash return requires an OpaqueBytes or OpaqueString root Cell"
  let output : Output := {
    name := returned.name
    ty := .native
    value := .transientHash [projection]
    span := returned.span}
  pure (output, .readCell fieldName destination ty, identity)

private def scalarValueReturn (returned : StateValueReturn) (ty : Ty) (stateKind : String)
    (read : String → Effect) (identity : MemberIdentity) :
    List Output × Option ReturnView × Effect × MemberIdentity :=
  let destination := s!"module{stateKind}Value_{returned.name}"
  let output : Output := {name := returned.name, ty, value := .ref destination, span := returned.span}
  ([output], none, read destination, identity)

private def recordValueReturn (returned : StateValueReturn) (environment : Types.CompositeEnv)
    (type : Types.CompositeType) (fields : List (String × Ty))
    (readEffect : String → List (String × Ty) → Effect) (identity : MemberIdentity) :
    List Output × Option ReturnView × Effect × MemberIdentity := Id.run do
  let destination := s!"moduleRecordValue_{returned.name}"
  let destinations := recordCellDestinations destination fields
  let read := readEffect destination destinations
  let values := destinations.flatMap fun (name, ty) =>
    match ty with
    | .bytes length =>
      (List.range length).map fun index =>
        Expr.cast .native (Expr.bytesAt (Expr.ref name : Expr (.bytes length)) index)
    | _ => (Expr.ref name : Expr ty).nativeCallFields
  let outputs : List Output := values.zipIdx.map fun (value, index) =>
    {name := s!"moduleRecordReturn_{returned.name}_{index}", ty := .native,
      value, span := returned.span}
  return (outputs, some {name := returned.name, environment, type, fields := outputs.map (·.name)},
    read, identity)

private def resolveCellValueReturn (expansion : Expansion) (moduleInstance : ModuleInstance)
    (returned : StateValueReturn) :
    Except Diagnostic (List Output × Option ReturnView × Effect × MemberIdentity) := do
  let (identity, fieldName, kind) ←
    resolveContractState expansion moduleInstance returned.span returned.state
  match kind with
  | .cell .opaqueBytes | .cell .opaqueString =>
    fail returned.span "opaque module Cell returns require opaqueCellHashReturns"
  | .cell ty =>
    pure (scalarValueReturn returned ty "Cell" (fun destination => .readCell fieldName destination ty) identity)
  | .tree (.composite environment type) => do
    let fields ← recordCellReadFields returned.span environment type
    pure (recordValueReturn returned environment type fields
      (fun destination destinations =>
        .readCompositePath fieldName destination [] type destinations) identity)
  | _ => fail returned.span "module return requires a root Cell"

private def resolveMapValueReturn (expansion : Expansion) (moduleInstance : ModuleInstance)
    (returned : MapValueReturn) :
    Except Diagnostic (List Output × Option ReturnView × Effect × MemberIdentity ×
      List StateInputCheck) := do
  let (identity, fieldName, kind) ←
    resolveContractState expansion moduleInstance returned.span returned.state
  match kind with
  | .map expectedKeyTy valueTy => do
    let (pathKey, keyChecks) ← resolveModuleMapKey returned.span expectedKeyTy returned.key "Map key"
    let .mk keyTy key := pathKey
    let (outputs, view, read, state) := scalarValueReturn returned.toStateValueReturn valueTy "Map"
      (fun destination => .readMap fieldName destination keyTy valueTy key) identity
    pure (outputs, view, read, state, keyChecks)
  | .tree (.map keyTy (.composite environment type)) => do
    let (pathKey, keyChecks) ← resolveModuleMapKey returned.span keyTy returned.key "Map key"
    let fields ← (LedgerValueType.ledgerRecordFields environment type).mapError fun message =>
      {span := returned.span, message}
    let (outputs, view, read, state) := recordValueReturn returned.toStateValueReturn
      environment type fields (fun destination destinations =>
        .readCompositePath fieldName destination [pathKey] type destinations) identity
    pure (outputs, view, read, state, keyChecks)
  | .tree (.recordMapKey keyEnvironment keyType valueTy) => do
    let (keyValues, keyChecks) ← resolveModuleRecordMapKey returned.span
      keyEnvironment keyType returned.key "Map key"
    let (outputs, view, read, state) := scalarValueReturn returned.toStateValueReturn valueTy "Map"
      (fun destination => .readRecordMap fieldName destination valueTy keyValues []) identity
    pure (outputs, view, read, state, keyChecks)
  | .tree (.recordMapComposite keyEnvironment keyType valueEnvironment valueType) => do
    let (keyValues, keyChecks) ← resolveModuleRecordMapKey returned.span
      keyEnvironment keyType returned.key "Map key"
    let fields ← (LedgerValueType.ledgerRecordFields valueEnvironment valueType).mapError
      fun message => {span := returned.span, message}
    let (outputs, view, read, state) := recordValueReturn
      returned.toStateValueReturn valueEnvironment valueType fields
      (fun destination destinations =>
        .readRecordMapComposite fieldName destination valueType keyValues destinations []) identity
    pure (outputs, view, read, state, keyChecks)
  | _ => fail returned.span "module lookup return requires a root Map"

def Internal.Expansion.resolveOperation (expansion : Expansion)
    (exported : ExportedMember) : Except Diagnostic ResolvedEntrypoint := do
  let exportName := exported.name
  unless exported.kind == .entrypoint do
    fail exported.span s!"module export '{exportName}' is not an entrypoint"
  let some origin := expansion.findInstance exported.identity.module
    | fail exported.span "module entrypoint origin is missing"
  let some entrypoint := origin.entrypoints.find? (·.member == exported.identity.member)
    | fail exported.span "module entrypoint metadata is missing"
  let circuit ← resolveTargetInModule entrypoint.span origin.key origin.members
    origin.imports entrypoint.circuit
  unless circuit.kind == .circuit || circuit.kind == .witness do
    fail entrypoint.span "module entrypoint must use a circuit or witness member"
  let resolvedEffects ← entrypoint.effects.mapM (resolveContractEffect expansion origin)
  let mapReturnsWithChecks ← entrypoint.mapReturns.mapM (resolveMapValueReturn expansion origin)
  let mapReturnChecks := mapReturnsWithChecks.flatMap fun (_, _, _, _, checks) => checks
  let mapReturns := mapReturnsWithChecks.map fun (outputs, view, effect, identity, _) =>
    (outputs, view, effect, identity)
  let stateInputChecks := resolvedEffects.flatMap (·.2.2) ++ mapReturnChecks
  let generatedInputs := stateInputChecks.foldl (fun inputs checked =>
    if inputs.any (·.name == checked.name) then inputs else inputs ++ [checked])
    ([] : List StateInputCheck)
  let callInputViews := generatedInputs.filterMap fun
    | .record view .. => some view
    | .scalar .. => none
  let generatedNames := generatedInputs.flatMap fun
    | .record view .. => view.fields.map Prod.fst
    | .scalar name .. => [name]
  let resolvedReturns ← entrypoint.opaqueCellHashReturns.mapM
    (resolveOpaqueCellHashReturn expansion origin)
  let cellReturns ← entrypoint.cellReturns.mapM
    (resolveCellValueReturn expansion origin)
  let valueReturns := cellReturns ++ mapReturns
  let returnStateIdentities := resolvedReturns.map (·.2.2) ++ valueReturns.map (·.2.2.2)
  let guards := entrypoint.effects.map (·.guard)
  pure {
    name := exportName
    identity := exported.identity
    circuit
    effects := resolvedEffects.map (·.1) ++ resolvedReturns.map (·.2.1) ++
      valueReturns.map (·.2.2.1)
    effectGuards := if guards.any Option.isSome then
      guards ++ List.replicate (resolvedReturns.length + valueReturns.length) none
      else []
    returns := entrypoint.returns ++ resolvedReturns.map (·.1) ++ valueReturns.flatMap (·.1)
    returnViews := valueReturns.filterMap (·.2.1)
    callInputs := entrypoint.callInputs ++ generatedNames
    callInputViews
    stateInputChecks
    stateIdentities := (resolvedEffects.flatMap (·.2.1) ++ returnStateIdentities).eraseDups
    span := entrypoint.span
    effectSpans := entrypoint.effects.map (·.span) ++
      entrypoint.opaqueCellHashReturns.map (·.span) ++ entrypoint.cellReturns.map (·.span) ++
      entrypoint.mapReturns.map (·.span)}

/-- Resolve a root-exported module entrypoint. Aliases affect only its visible
name. Circuit and state references retain their original member identities. -/
def Expansion.resolveEntrypoint (expansion : Expansion) (root : ModuleKey)
    (exportName : String) : Except Diagnostic ResolvedEntrypoint := do
  let some rootInstance := expansion.findInstance root
    | fail {} "unknown root module specialization"
  let some exported := rootInstance.exports.find? (·.name == exportName)
    | fail rootInstance.span s!"module root does not export '{exportName}'"
  Expansion.resolveOperation expansion exported

end Noctium.Modules
