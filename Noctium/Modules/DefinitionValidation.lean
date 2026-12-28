import Noctium.Modules.Definition
import Noctium.Modules.Limits

namespace Noctium.Modules

open Lean Noctium.Modules.Internal

private def moduleMapKeySourceNodes : ModuleMapKey → Nat
  | .mk .. => 0
  | .argument .. => 1

private def importViewNames (definition : Definition) : List String :=
  definition.imports.map (·.viewName)

/-- Registration receives the exact Lean constant name from the elaborator. -/
def registerDefinition (sourceName : Name) (definition : Definition) :
    Except Diagnostic Registered := do
  let _ ← nameEncodingSize definition.span 128 sourceName
  if sourceName == .anonymous then fail definition.span "anonymous module source identity"
  pure {sourceName, definition}

def Registry.register (registry : Registry) (sourceName : Name) (definition : Definition) :
    Except Diagnostic Registry := do
  let registered ← registerDefinition sourceName definition
  if (lookupRegistered registry sourceName).isSome then
    fail definition.span s!"duplicate module source identity '{sourceSpanName sourceName}'"
  pure {modules := registry.modules ++ [registered]}

private def validateLimits (limits : Limits) : Except Diagnostic Unit := do
  let hard : Limits := {}
  if limits.maxModules > hard.maxModules || limits.maxModuleInstances > hard.maxModuleInstances ||
      limits.maxSourceNodes > hard.maxSourceNodes || limits.maxSourceDepth > hard.maxSourceDepth ||
      limits.maxExpansionDepth > hard.maxExpansionDepth || limits.maxExpandedNodes > hard.maxExpandedNodes ||
      limits.maxArguments > hard.maxArguments || limits.maxNaturalValue > hard.maxNaturalValue ||
      limits.maxCanonicalKeyBytes > hard.maxCanonicalKeyBytes ||
      limits.maxCanonicalBytes > hard.maxCanonicalBytes then
    resource {} "requested limits exceed hard policy"

def Internal.validateNominalUInt (span : SourceSpan) (value : Types.CompositeType)
    (nominalUInt? : Option NominalUIntType) : Except Diagnostic Unit := do
  if let some nominalUInt := nominalUInt? then
    validText span nominalUInt.name
    if nominalUInt.maximum > ScalarPolicy.maxUint then
      resource span "module nominal UInt bound"
    unless value == .scalar (.uint nominalUInt.maximum) do
      fail span "module nominal UInt identity does not match its scalar type"

def Internal.validateNominalFieldPaths (span : SourceSpan)
    (value : Types.CompositeType) (environment : Types.CompositeEnv)
    (fields : List (List String × String)) : Except Diagnostic Unit := do
  unless uniqueStrings (fields.map (fun (path, _) => String.intercalate "." path)) do
    fail span "duplicate module nominal Field path"
  for (path, identity) in fields do
    unless Types.validDeclId identity do
      fail span s!"invalid module nominal Field identity '{identity}'"
    let [name] := path | fail span "module nominal Field paths must name one flat record field"
    unless Types.validFieldName name do
      fail span s!"invalid module nominal Field path '{name}'"
    let .structure typeId := value
      | fail span "module nominal Field paths require a flat named record"
    let some declaration := environment.structures.find? (·.id == typeId)
      | fail span s!"module nominal Field record '{typeId}' is missing"
    let some field := declaration.fields.find? (·.name == name)
      | fail span s!"module nominal Field path '{name}' does not exist"
    unless field.type == .scalar .native do
      fail span s!"module nominal Field path '{name}' must have Native physical type"

def Internal.validateDefinition (limits : Limits) (definition : Definition) :
    Except Diagnostic Nat := do
  if definition.parameters.length > limits.maxArguments then resource definition.span "module parameter count"
  if definition.members.length > limits.maxSourceNodes then resource definition.span "module members"
  if definition.imports.length > limits.maxSourceNodes then resource definition.span "module imports"
  if definition.exports.length > limits.maxSourceNodes then resource definition.span "module exports"
  unless uniqueStrings (definition.parameters.map (·.name)) do
    fail definition.span "duplicate Noctium module parameter"
  for parameter in definition.parameters do validText definition.span parameter.name
  let memberIds := definition.members.map (·.id)
  if memberIds.eraseDups.length != memberIds.length then
    fail definition.span "duplicate Noctium module member identity"
  let mut sourceExportTypeNodes := 0
  for sourceMember in definition.members do
    validText sourceMember.span sourceMember.name
    if sourceMember.id > 18446744073709551615 then resource sourceMember.span "module member identity"
    match sourceMember.kind, sourceMember.moduleTarget? with
    | .module, none =>
      fail sourceMember.span s!"module member '{sourceMember.name}' has no target module"
    | .module, some target =>
      let _ ← nameEncodingSize sourceMember.span limits.maxSourceDepth target
    | _, some _ =>
      fail sourceMember.span "module target is only valid on a module member"
    | _, none => pure ()
    if sourceMember.typeInfo?.isSome then
      fail sourceMember.span "module source cannot provide pre-resolved type metadata"
    if sourceMember.kind == .type && sourceMember.typeTemplate?.isNone then
      fail sourceMember.span s!"type member '{sourceMember.name}' has no checked type template"
    if sourceMember.typeTemplate?.isSome && sourceMember.kind != .type then
      fail sourceMember.span "type template is only valid on a type module member"
    if (sourceMember.stateKind?.isSome || sourceMember.stateSchema?.isSome || sourceMember.sealed) &&
        sourceMember.kind != .state then
      fail sourceMember.span "state kind is only valid on a state module member"
    if sourceMember.stateKind?.isSome && sourceMember.stateSchema?.isSome then
      fail sourceMember.span "state member has both concrete and generic type metadata"
    if let some schema := sourceMember.stateSchema? then
      let validateScalar (scalar : ModuleScalarType) : Except Diagnostic Unit := do
        match scalar with
        | .native | .bool => pure ()
        | .uint (.literal maximum) =>
          if maximum > limits.maxNaturalValue then resource sourceMember.span "module state unsigned bound"
        | .uint (.parameter name) =>
          validText sourceMember.span name
          unless definition.parameters.any (fun parameter =>
              parameter.name == name && parameter.kind == .natural) do
            fail sourceMember.span s!"module state width '{name}' is not a natural parameter"
        | .parameter name =>
          validText sourceMember.span name
          unless definition.parameters.any (fun parameter =>
              parameter.name == name && parameter.kind == .type) do
            fail sourceMember.span s!"module state type '{name}' is not a type parameter"
      match schema with
      | .cell value => validateScalar value
      | .map key value => validateScalar key *> validateScalar value
    if let some sourceExport := sourceMember.sourceExport? then
      unless sourceMember.kind == .circuit || sourceMember.kind == .witness do
        fail sourceMember.span "source helper export must belong to a circuit or witness member"
      let _ ← nameEncodingSize sourceExport.span limits.maxSourceDepth sourceExport.program
      validText sourceExport.span sourceExport.exportName
      if sourceExport.arguments.length > limits.maxArguments then
        resource sourceExport.span "source export argument count"
      for argument in sourceExport.arguments do
        match argument with
        | .typeValue value | .checkedTypeValue value _ =>
          let nodeLimit := min limits.maxExpandedNodes Types.defaultLimits.maxLayoutNodes
          let remaining ← consumeTypeNodes sourceExport.span nodeLimit value
          sourceExportTypeNodes := sourceExportTypeNodes + (nodeLimit - remaining)
          if sourceExportTypeNodes > limits.maxSourceNodes then
            resource sourceExport.span "source export type arguments"
        | .typeParameter name | .naturalParameter name => validText sourceExport.span name
        | .naturalValue value =>
          if value > limits.maxNaturalValue then resource sourceExport.span "source export natural argument"
  let entrypointIds := definition.entrypoints.map (·.member)
  if entrypointIds.eraseDups.length != entrypointIds.length then
    fail definition.span "duplicate module entrypoint member identity"
  unless uniqueStrings (definition.entrypoints.map (·.name)) do
    fail definition.span "duplicate module entrypoint name"
  if definition.entrypoints.length > limits.maxSourceNodes then
    resource definition.span "module entrypoints"
  let mut recordEffectFields := 0
  for entrypoint in definition.entrypoints do
    validText entrypoint.span entrypoint.name
    let some sourceMember := definition.members.find? (·.id == entrypoint.member)
      | fail entrypoint.span s!"unknown module entrypoint member '{entrypoint.member}'"
    unless sourceMember.kind == .entrypoint && sourceMember.name == entrypoint.name do
      fail entrypoint.span "module entrypoint metadata does not match its member declaration"
    if entrypoint.effects.length > limits.maxSourceNodes then
      resource entrypoint.span "module entrypoint effects"
    if entrypoint.opaqueCellHashReturns.length + entrypoint.returns.length +
        entrypoint.cellReturns.length + entrypoint.mapReturns.length > limits.maxSourceNodes then
      resource entrypoint.span "module entrypoint returns"
    unless uniqueStrings (entrypoint.opaqueCellHashReturns.map (·.name) ++
        entrypoint.cellReturns.map (·.name) ++ entrypoint.mapReturns.map (·.name) ++
        entrypoint.returns.map (·.name)) do
      fail entrypoint.span "duplicate module entrypoint return name"
    if entrypoint.callInputs.length > limits.maxSourceNodes then
      resource entrypoint.span "module entrypoint call arguments"
    for name in entrypoint.callInputs do
      validText entrypoint.span name
    for returned in entrypoint.opaqueCellHashReturns do
      validText returned.span returned.name
      unless Types.validFieldName returned.name do
        fail returned.span s!"invalid module return name '{returned.name}'"
    for returned in entrypoint.returns do
      validText returned.span returned.name
      unless Types.validFieldName returned.name do
        fail returned.span s!"invalid module return name '{returned.name}'"
      match returned.ty.validate Capabilities.crypto with
      | .ok _ => pure ()
      | .error message => fail returned.span message
    for returned in entrypoint.cellReturns ++ entrypoint.mapReturns.map (·.toStateValueReturn) do
      validText returned.span returned.name
      unless Types.validFieldName returned.name do
        fail returned.span s!"invalid module return name '{returned.name}'"
    for returned in entrypoint.mapReturns do
      match returned.key with
      | .argument name _ => validText returned.span name
      | .mk .. => pure ()
    for effect in entrypoint.effects do
      if effect.span.file.utf8ByteSize > 4096 then resource effect.span "module source span"
      match effect.effect with
      | .writeCellOutput _ outputName => validText effect.span outputName
      | .readRecordCell _ destination => validText effect.span destination
      | .writeCellInput _ inputName _ => validText effect.span inputName
      | .writeMapInput _ key inputName _ => do
        validText effect.span inputName
        match key with
        | .argument name _ => validText effect.span name
        | .mk .. => pure ()
      | .writeRecordCell _ fields =>
        if fields.length > Noctium.maxEntrypointReturnFields then
          resource effect.span "record Cell fields"
        recordEffectFields := recordEffectFields + fields.length
        for (field, _) in fields do validText effect.span field
      | _ => pure ()
  for sourceMember in definition.members do
    if sourceMember.kind == .entrypoint && !entrypointIds.contains sourceMember.id then
      fail sourceMember.span s!"entrypoint member '{sourceMember.name}' has no entrypoint metadata"
  unless uniqueStrings (importViewNames definition) do
    fail definition.span "duplicate Noctium module import view"
  for item in definition.imports do
    validText item.span item.viewName
    match item.target with
    | .registered target =>
      let _ ← nameEncodingSize item.span limits.maxSourceDepth target
    | .moduleMember viewName localName =>
      validText item.span viewName
      validText item.span localName
    if item.arguments.length > limits.maxArguments then resource item.span "module import arguments"
    if item.selections.length > limits.maxSourceNodes then resource item.span "module import selections"
    let selectionKeys := item.selections.map fun selection =>
      (selection.sourceName, selection.localName)
    if selectionKeys.eraseDups.length != selectionKeys.length then
      fail item.span "duplicate Noctium module import selection"
    unless uniqueStrings (item.selections.map (·.localName)) do
      fail item.span "ambiguous local name in Noctium module import view"
    for selection in item.selections do
      validText selection.span selection.sourceName
      validText selection.span selection.localName
  unless uniqueStrings (definition.exports.map (·.name)) do
    fail definition.span "duplicate Noctium module export name"
  for item in definition.exports do
    validText item.span item.name
    match item.target with
    | .localMember id =>
      let some sourceMember := definition.members.find? (·.id == id)
        | fail item.span s!"unknown module member identity '{id}'"
      unless sourceMember.visibility == .«public» do
        fail item.span s!"private module member '{sourceMember.name}' cannot be exported"
    | .importedMember viewName localName => do
      validText item.span viewName
      validText item.span localName
  pure (definition.parameters.length + definition.members.length +
    definition.imports.length + definition.exports.length + definition.entrypoints.length + recordEffectFields +
    definition.entrypoints.foldl (fun count entry =>
      count + entry.effects.length + entry.returns.length + entry.opaqueCellHashReturns.length +
        entry.cellReturns.length + entry.mapReturns.length + entry.callInputs.length +
        entry.effects.foldl (fun nodes effect => nodes + match effect.effect with
          | .writeMapInput _ key _ _ => moduleMapKeySourceNodes key
          | _ => 0) 0 +
        entry.mapReturns.foldl (fun nodes returned =>
          nodes + moduleMapKeySourceNodes returned.key) 0) 0 +
    definition.imports.foldl (fun count item => count + item.arguments.length + item.selections.length) 0 +
    definition.members.foldl (fun count member => count + match member.stateSchema? with
      | none => 0
      | some (.cell value) => 1 + (match value with | .uint _ => 2 | _ => 1)
      | some (.map key value) => 1 +
        (match key with | .uint _ => 2 | _ => 1) +
        (match value with | .uint _ => 2 | _ => 1)) 0 +
    definition.members.foldl (fun count item => count +
      (item.sourceExport?.map (fun sourceExport => 1 + sourceExport.arguments.length)).getD 0) 0 +
    sourceExportTypeNodes)

def Internal.validateRegistry (limits : Limits) (registry : Registry) : Except Diagnostic Nat := do
  validateLimits limits
  if registry.modules.length > limits.maxModules then resource {} "registered module count"
  let names := registry.modules.map (·.sourceName)
  if names.eraseDups.length != names.length then fail {} "duplicate registered module source identity"
  let mut total := 0
  for module in registry.modules do
    let _ ← nameEncodingSize module.definition.span limits.maxSourceDepth module.sourceName
    total := total + (← validateDefinition limits module.definition)
    if total > limits.maxSourceNodes then resource module.definition.span "module source nodes"
  for module in registry.modules do
    for item in module.definition.imports do
      match item.target with
      | .registered target =>
        unless (lookupRegistered registry target).isSome do
          fail item.span s!"unknown imported module '{sourceSpanName target}'"
      | .moduleMember .. => pure ()
    for member in module.definition.members do
      if let some target := member.moduleTarget? then
        unless (lookupRegistered registry target).isSome do
          fail member.span s!"unknown target module '{sourceSpanName target}'"
  pure total

end Noctium.Modules
