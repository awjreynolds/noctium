import Noctium.Modules.Definition
import Noctium.Modules.Limits

namespace Noctium.Modules

open Noctium.Helpers.Specialization Noctium.Modules.Internal

private abbrev TypeEnvironment := List (String × ModuleTypeValue)

private abbrev NaturalEnvironment := List (String × Nat)

private def canonicalField (field : Types.Field) : Types.Field :=
  {field with span := {}}

private def canonicalVariant (variant : Types.VariantDecl) : Types.VariantDecl :=
  {variant with
    span := {}
    fields := variant.fields.map canonicalField}

private def canonicalCompositeEnvironment (environment : Types.CompositeEnv) : Types.CompositeEnv :=
  let structures := (environment.structures.map fun declaration =>
    {declaration with
      span := {}
      fields := declaration.fields.map canonicalField}).mergeSort fun left right => decide (left.id < right.id)
  let enumerations := (environment.enumerations.map fun declaration =>
    {declaration with
      span := {}
      variants := declaration.variants.map canonicalVariant}).mergeSort fun left right => decide (left.id < right.id)
  {structures, enumerations}

def Internal.normalizeModuleTypeValue (limits : Limits) (span : SourceSpan)
    (value : Types.CompositeType) (environment : Option Types.CompositeEnv) :
    Except Diagnostic (ModuleTypeValue × Option Types.CompositeEnv) := do
  let _ ← consumeTypeNodes span
    (min limits.maxExpandedNodes Types.defaultLimits.maxLayoutNodes) value
  let reachable := canonicalCompositeEnvironment ((environment.getD {}).reachable value)
  unless value.referencedIds.isEmpty do
    match Types.checkedLayout Types.defaultLimits reachable value with
    | .ok _ => pure ()
    | .error diagnostic => fail span diagnostic.message
  let reachable? := if reachable.structures.isEmpty && reachable.enumerations.isEmpty then
      none else some reachable
  pure ({value, environment := reachable}, reachable?)

def Internal.normalizeTypeEnvironments (limits : Limits) (span : SourceSpan)
    (arguments : List SpecializationArgument) (environments : List (Option Types.CompositeEnv)) :
    Except Diagnostic (List (Option Types.CompositeEnv)) := do
  let environments := if environments.isEmpty then
      List.replicate arguments.length none else environments
  unless environments.length == arguments.length do
    fail span "Noctium module type environment count does not match its arguments"
  (arguments.zip environments).mapM fun (argument, environment) =>
    match argument, environment with
    | .type value, environment => do
      let (_, environment) ← normalizeModuleTypeValue limits span value environment
      pure environment
    | .natural _, none => pure none
    | .natural _, some _ => fail span "Noctium natural arguments cannot carry a type environment"

def Internal.mergeCompositeEnvironments (span : SourceSpan)
    (left right : Types.CompositeEnv) : Except Diagnostic Types.CompositeEnv := do
  let mut structures := left.structures
  let mut enumerations := left.enumerations
  for candidate in right.structures do
    if enumerations.any (·.id == candidate.id) then
      fail span s!"conflicting module composite declaration '{candidate.id}'"
    if let some prior := structures.find? (·.id == candidate.id) then
      let priorLayout := Types.CompositeType.fingerprint left (.structure prior.id)
      let candidateLayout := Types.CompositeType.fingerprint right (.structure candidate.id)
      unless priorLayout == candidateLayout do
        fail span s!"conflicting module structure layout '{candidate.id}'"
    else
      structures := structures ++ [candidate]
  for candidate in right.enumerations do
    if structures.any (·.id == candidate.id) then
      fail span s!"conflicting module composite declaration '{candidate.id}'"
    if let some prior := enumerations.find? (·.id == candidate.id) then
      let priorLayout := Types.CompositeType.fingerprint left (.enumeration prior.id)
      let candidateLayout := Types.CompositeType.fingerprint right (.enumeration candidate.id)
      unless priorLayout == candidateLayout do
        fail span s!"conflicting module enumeration layout '{candidate.id}'"
    else
      enumerations := enumerations ++ [candidate]
  pure (canonicalCompositeEnvironment {structures, enumerations})

def Internal.mergeTypeEnvironments (span : SourceSpan)
    (environments : List (Option Types.CompositeEnv)) :
    Except Diagnostic Types.CompositeEnv := do
  environments.foldlM (fun accumulated environment =>
    mergeCompositeEnvironments span accumulated (environment.getD {})) {}

def Internal.moduleTypesEnvironment (span : SourceSpan) (types : TypeEnvironment) :
    Except Diagnostic Types.CompositeEnv :=
  mergeTypeEnvironments span (types.map fun (_, value) =>
    if value.environment.structures.isEmpty && value.environment.enumerations.isEmpty then none
    else some value.environment)

def Internal.bindArguments (limits : Limits) (span : SourceSpan)
    (parameters : List TypeParameter) (arguments : List SpecializationArgument)
    (typeEnvironments : List (Option Types.CompositeEnv) := []) :
    Except Diagnostic (TypeEnvironment × NaturalEnvironment × List (Option Types.CompositeEnv)) := do
  if parameters.length > limits.maxArguments || arguments.length > limits.maxArguments then
    resource span "module argument count"
  unless parameters.length == arguments.length do
    fail span "Noctium module specialization arity mismatch"
  let typeEnvironments ← normalizeTypeEnvironments limits span arguments typeEnvironments
  let mut types : TypeEnvironment := []
  let mut naturals : NaturalEnvironment := []
  let mut remainingNodes := min limits.maxExpandedNodes Types.defaultLimits.maxLayoutNodes
  let bindings := (parameters.zip arguments).zip typeEnvironments
  for ((parameter, argument), environment) in bindings do
    match parameter.kind, argument with
    | .type, .type value => do
      remainingNodes ← consumeTypeNodes span remainingNodes value
      let (moduleType, _) ← normalizeModuleTypeValue limits span value environment
      types := (parameter.name, moduleType) :: types
    | .natural, .natural value => do
      if value > limits.maxNaturalValue then resource span "module natural argument"
      naturals := (parameter.name, value) :: naturals
    | _, _ => fail span s!"Noctium module specialization kind mismatch for '{parameter.name}'"
  pure (types, naturals, typeEnvironments)

def Internal.resolveArgument (limits : Limits) (span : SourceSpan)
    (types : TypeEnvironment) (naturals : NaturalEnvironment) :
    ModuleArgument → Except Diagnostic (SpecializationArgument × Option Types.CompositeEnv)
  | .typeValue value => do
    let (moduleType, environment) ← normalizeModuleTypeValue limits span value none
    pure (.type moduleType.value, environment)
  | .checkedTypeValue value environment => do
    let (moduleType, environment) ← normalizeModuleTypeValue limits span value (some environment)
    pure (.type moduleType.value, environment)
  | .typeParameter name => do
    let some moduleType := types.lookup name
      | fail span s!"unbound Noctium module type parameter '{name}'"
    let environment := if moduleType.environment.structures.isEmpty &&
        moduleType.environment.enumerations.isEmpty then none else some moduleType.environment
    pure (.type moduleType.value, environment)
  | .naturalValue value => do
    if value > limits.maxNaturalValue then resource span "module natural argument"
    pure (.natural value, none)
  | .naturalParameter name => do
    let some value := naturals.lookup name
      | fail span s!"unbound Noctium module natural parameter '{name}'"
    pure (.natural value, none)

private def resolveStateScalar (limits : Limits) (span : SourceSpan)
    (types : TypeEnvironment) (naturals : NaturalEnvironment) :
    ModuleScalarType → Except Diagnostic Ty
  | .native => pure .native
  | .bool => pure .bool
  | .uint (.literal maximum) => do
    if maximum > limits.maxNaturalValue then resource span "module state unsigned bound"
    match ScalarPolicy.validate (.uint maximum) with
    | .ok _ => pure (.uint maximum)
    | .error message => fail span message
  | .uint (.parameter name) => do
    let some maximum := naturals.lookup name
      | fail span s!"unbound Noctium module natural parameter '{name}'"
    if maximum > limits.maxNaturalValue then resource span "module state unsigned bound"
    match ScalarPolicy.validate (.uint maximum) with
    | .ok _ => pure (.uint maximum)
    | .error message => fail span message
  | .parameter name => do
    let some moduleType := types.lookup name
      | fail span s!"unbound Noctium module type parameter '{name}'"
    match moduleType.value with
    | .scalar ty =>
      match ty with
      | .native => pure .native
      | .bool => pure .bool
      | .uint maximum => do
        if maximum > limits.maxNaturalValue then resource span "module state unsigned bound"
        match ScalarPolicy.validate (.uint maximum) with
        | .ok _ => pure (.uint maximum)
        | .error message => fail span message
      | .bytes _ => fail span "module byte state parameters require a composite bytes type"
      | .opaqueBytes | .opaqueString => pure ty
      | .jubjubScalar | .jubjubPoint =>
        fail span "Jubjub state parameters are not supported by module specialization"
      | .foreign _ => fail span "foreign state parameters are not supported by module specialization"
    | _ => fail span s!"Noctium ledger state parameter '{name}' must specialize to a scalar; aggregate ledger state is not supported"

private def resolveModuleMapKeyType (limits : Limits) (span : SourceSpan)
    (types : TypeEnvironment) (naturals : NaturalEnvironment)
    (value : ModuleScalarType) : Except Diagnostic Ty := do
  match value with
  | .parameter name => do
    let some moduleType := types.lookup name
      | fail span s!"unbound Noctium module type parameter '{name}'"
    match moduleType.value with
    | .bytes length => pure (.bytes length)
    | .scalar (.foreign kind) => pure (.foreign kind)
    | _ => resolveStateScalar limits span types naturals value
  | _ => resolveStateScalar limits span types naturals value

private def resolveModuleCellKind (limits : Limits) (span : SourceSpan)
    (types : TypeEnvironment) (naturals : NaturalEnvironment)
    (value : ModuleScalarType) : Except Diagnostic StateKind := do
  match value with
  | .parameter name =>
    let some moduleType := types.lookup name
      | fail span s!"unbound Noctium module type parameter '{name}'"
    match moduleType.value with
    | .structure _ => do
      match LedgerValueType.cellRecordFields moduleType.environment moduleType.value with
      | .ok _ => pure (.tree (.composite moduleType.environment moduleType.value))
      | .error message => fail span message
    | .scalar .jubjubScalar => pure (.cell .jubjubScalar)
    | .scalar .jubjubPoint => pure (.cell .jubjubPoint)
    | .scalar (.foreign kind) => pure (.cell (.foreign kind))
    | _ => .cell <$> resolveStateScalar limits span types naturals value
  | _ => .cell <$> resolveStateScalar limits span types naturals value

private def moduleRecordType? (types : TypeEnvironment) : ModuleScalarType → Option ModuleTypeValue
  | .parameter name => do
    let type ← types.lookup name
    match type.value with
    | .structure _ => some type
    | _ => none
  | _ => none

private def resolveModuleMapValueType (limits : Limits) (span : SourceSpan)
    (types : TypeEnvironment) (naturals : NaturalEnvironment)
    (value : ModuleScalarType) : Except Diagnostic Ty := do
  if let .parameter name := value then
    if let some moduleType := types.lookup name then
      match moduleType.value with
      | .scalar .jubjubScalar => return .jubjubScalar
      | .scalar .jubjubPoint => return .jubjubPoint
      | .scalar (.foreign kind) => return .foreign kind
      | _ => pure ()
  resolveStateScalar limits span types naturals value

def Internal.resolveModuleStateKind (limits : Limits) (span : SourceSpan)
    (types : TypeEnvironment) (naturals : NaturalEnvironment) :
    ModuleStateKind → Except Diagnostic StateKind
  | .cell value => resolveModuleCellKind limits span types naturals value
  | .map key value => do
    let recordValue := moduleRecordType? types value
    if let some recordKey := moduleRecordType? types key then
      discard <| (LedgerValueType.ledgerRecordFields
        recordKey.environment recordKey.value).mapError fun message => {span, message}
      if let some recordValue := recordValue then
        discard <| (LedgerValueType.ledgerRecordFields
          recordValue.environment recordValue.value).mapError fun message => {span, message}
        return .tree (.recordMapComposite recordKey.environment recordKey.value
          recordValue.environment recordValue.value)
      let valueTy ← resolveStateScalar limits span types naturals value
      if valueTy.isOpaqueBytes || valueTy.isOpaqueString then
        fail span "opaque types are not supported by module Map state specialization"
      return .tree (.recordMapKey recordKey.environment recordKey.value valueTy)
    let keyTy ← resolveModuleMapKeyType limits span types naturals key
    if keyTy.isOpaqueBytes || keyTy.isOpaqueString then
      fail span "opaque types are not supported by module Map state specialization"
    if let some recordValue := recordValue then
      discard <| (LedgerValueType.ledgerRecordFields
        recordValue.environment recordValue.value).mapError fun message => {span, message}
      return .tree (.map keyTy (.composite recordValue.environment recordValue.value))
    let valueTy ← resolveModuleMapValueType limits span types naturals value
    if valueTy.isOpaqueBytes || valueTy.isOpaqueString then
      fail span "opaque types are not supported by module Map state specialization"
    pure (.map keyTy valueTy)

end Noctium.Modules
