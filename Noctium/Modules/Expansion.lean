import Noctium.Modules.DefinitionValidation
import Noctium.Modules.InstanceKey

namespace Noctium.Modules

open Lean Noctium.Helpers.Specialization Noctium.Modules.Internal

private structure ExpansionState where
  registry : Registry
  limits : Limits
  instances : List ModuleInstance := []
  active : List Name := []
  digests : List (Nat × ModuleKey) := []
  expandedNodes : Nat := 0
  canonicalBytes : Nat := 0
  deriving Inhabited

private abbrev ExpandM := StateT ExpansionState (Except Diagnostic)

private def liftE (value : Except Diagnostic α) : ExpandM α := do
  match value with
  | .ok result => pure result
  | .error diagnostic => throw diagnostic

private def findIdentityMember (state : ExpansionState) (currentKey : ModuleKey)
    (currentMembers : List Member) (identity : MemberIdentity) : Option Member := do
  if identity.module == currentKey then
    currentMembers.find? fun sourceMember =>
      sourceMember.id == identity.member && sourceMember.kind == identity.kind
  else
    let moduleInstance ← lookupInstance state.instances identity.module
    moduleInstance.members.find? fun sourceMember =>
      sourceMember.id == identity.member && sourceMember.kind == identity.kind

private def resolveImportTarget (state : ExpansionState) (span : SourceSpan)
    (currentKey : ModuleKey) (currentMembers : List Member)
    (views : List ImportedView) : ImportTarget → ExpandM Name
  | .registered sourceName => pure sourceName
  | .moduleMember viewName localName => do
    let identity ← liftE <| resolveTargetInModule span currentKey currentMembers views
      (.importedMember viewName localName)
    unless identity.kind == .module do
      liftE <| fail span s!"module import target '{viewName}.{localName}' is not a module member"
    let some sourceMember := findIdentityMember state currentKey currentMembers identity
      | liftE <| fail span s!"module import target '{viewName}.{localName}' is unavailable"
    let some sourceName := sourceMember.moduleTarget?
      | liftE <| fail span s!"module member '{sourceMember.name}' has no target module"
    pure sourceName

private def validateModuleEntrypoints (state : ExpansionState)
    (key : ModuleKey) (members : List Member) (views : List ImportedView)
    (entrypoints : List ModuleEntrypoint) : Except Diagnostic Unit := do
  for entrypoint in entrypoints do
    let circuitIdentity ← resolveTargetInModule entrypoint.span key members views entrypoint.circuit
    unless circuitIdentity.kind == .circuit || circuitIdentity.kind == .witness do
      fail entrypoint.span "module entrypoint must use a circuit or witness member"
    let some _ := findIdentityMember state key members circuitIdentity
      | fail entrypoint.span "module entrypoint circuit identity is unavailable"
    for effectSpec in entrypoint.effects do
      let stateTarget? := match effectSpec.effect with
        | .readCell target _ _ | .readMap target _ _ _ _
        | .writeCell target _ _ | .writeCellOutput target _ | .writeMap target _ _ _ _
        | .readRecordCell target _ | .writeRecordCell target _ | .writeCellInput target _ _
        | .writeMapInput target _ _ _
        | .requireAbsent target _ _ => some target
        | .require _ => none
      if let some stateTarget := stateTarget? then
        let identity ← resolveStateTargetInModule effectSpec.span key members views stateTarget
        unless identity.kind == .state do
          fail effectSpec.span "module state effect target is not a state member"
        let some stateMember := findIdentityMember state key members identity
          | fail effectSpec.span "module state declaration identity is unavailable"
        match effectSpec.effect, stateMember.stateKind? with
        | .readCell _ _ ty, some (.cell actual) | .writeCell _ ty _, some (.cell actual) =>
          unless ty == actual do
            fail effectSpec.span s!"module effect type does not match state member '{stateMember.name}'"
        | .writeCellOutput .., some (.cell _) => pure ()
        | .readRecordCell .., some (.tree (.composite ..))
        | .writeCellInput .., some (.cell _)
        | .writeCellInput .., some (.tree (.composite ..))
        | .writeRecordCell .., some (.tree (.composite ..))
        | .writeMapInput .., some (.map ..)
        | .writeMapInput .., some (.tree (.map _ (.composite ..)))
        | .writeMapInput .., some (.tree (.recordMapKey ..))
        | .writeMapInput .., some (.tree (.recordMapComposite ..)) => pure ()
        | .readMap _ _ keyTy valueTy _, some (.map actualKeyTy actualValueTy)
        | .writeMap _ keyTy valueTy _ _, some (.map actualKeyTy actualValueTy) =>
          unless keyTy == actualKeyTy && valueTy == actualValueTy do
            fail effectSpec.span s!"module effect type does not match state member '{stateMember.name}'"
        | .requireAbsent _ keyTy _, some (.map actualKeyTy _) =>
          unless keyTy == actualKeyTy do
            fail effectSpec.span s!"module effect key type does not match state member '{stateMember.name}'"
        | _, none => fail effectSpec.span s!"state member '{stateMember.name}' has no declared type"
        | .require _ , _ => pure ()
        | .readCell .., _ | .writeCell .., _ | .writeCellOutput .., _ |
            .readRecordCell .., _ | .writeRecordCell .., _ | .writeCellInput .., _ |
            .readMap .., _ | .writeMap .., _ | .writeMapInput .., _ |
            .requireAbsent .., _ =>
          fail effectSpec.span s!"module effect type does not match state member '{stateMember.name}'"
    for returned in entrypoint.opaqueCellHashReturns do
      let identity ← resolveStateTargetInModule returned.span key members views returned.state
      unless identity.kind == .state do
        fail returned.span "module hash return target is not a state member"
      let some stateMember := findIdentityMember state key members identity
        | fail returned.span "module hash return state declaration identity is unavailable"
      match stateMember.stateKind? with
      | some (.cell .opaqueBytes) | some (.cell .opaqueString) => pure ()
      | some (.cell _) => fail returned.span "module hash return requires an OpaqueBytes or OpaqueString root Cell"
      | some (.map ..) | some (.tree ..) | some (.merkleTree _) |
          some (.historicMerkleTree _) | some .opaqueString =>
        fail returned.span "module hash return requires an OpaqueBytes or OpaqueString root Cell"
      | none => fail returned.span "module hash return state has no declared type"

mutual
  private partial def instantiate (span : SourceSpan) (sourceName : Name)
      (arguments : List SpecializationArgument)
      (typeEnvironments : List (Option Types.CompositeEnv) := []) : ExpandM ModuleInstance := do
    let state ← get
    let some registered := lookupRegistered state.registry sourceName
      | liftE (fail span s!"unknown imported module '{sourceSpanName sourceName}'")
    let definition := registered.definition
    let (types, naturals, typeEnvironments) ← liftE (bindArguments state.limits span
      definition.parameters arguments typeEnvironments)
    let key : ModuleKey := {sourceName, arguments, typeEnvironments}
    if state.active.contains sourceName then
      liftE (fail span s!"Noctium module import cycle at '{sourceSpanName sourceName}'")
    if let some cachedInstance := lookupInstance state.instances key then return cachedInstance
    if state.instances.length + state.active.length >= state.limits.maxModuleInstances then
      liftE (resource span "module instance count before expansion")
    if state.active.length >= state.limits.maxExpansionDepth then
      liftE (resource span "module expansion depth")
    let nodeCost ← liftE (validateDefinition state.limits definition)
    if nodeCost > state.limits.maxExpandedNodes ||
        state.expandedNodes > state.limits.maxExpandedNodes - nodeCost then
      liftE (resource span "expanded module nodes before substitution")
    let keyBytes ← liftE (keyEncodingSize state.limits span key)
    if keyBytes > state.limits.maxCanonicalKeyBytes then
      liftE (resource span "canonical module identity key size")
    if keyBytes > state.limits.maxCanonicalBytes ||
        state.canonicalBytes > state.limits.maxCanonicalBytes - keyBytes then
      liftE (resource span "total canonical module identity bytes")
    let encoding := encodeKey key
    if encoding.utf8ByteSize != keyBytes then
      liftE (fail span "internal canonical module identity size mismatch")
    let digest := stableDigest encoding
    liftE (checkDigestCollision span digest key state.digests)
    set {state with
      active := sourceName :: state.active
      digests := (digest, key) :: state.digests
      canonicalBytes := state.canonicalBytes + keyBytes
      expandedNodes := state.expandedNodes + nodeCost}
    let mut resolvedMembers : List Member := []
    for sourceMember in definition.members do
      let mut resolvedMember := sourceMember
      if let some schema := sourceMember.stateSchema? then
        let kind ← liftE (resolveModuleStateKind state.limits sourceMember.span
          types naturals schema)
        resolvedMember := {resolvedMember with stateKind? := some kind}
      if let some template := sourceMember.typeTemplate? then
        let typeLimits : Noctium.Helpers.Specialization.Limits := {
          maxSourceNodes := state.limits.maxSourceNodes
          maxExpandedNodes := state.limits.maxExpandedNodes
          maxTypeArguments := state.limits.maxArguments
          maxNaturalValue := state.limits.maxNaturalValue}
        let moduleEnvironment ← liftE (moduleTypesEnvironment template.span types)
        let composites ← liftE (mergeCompositeEnvironments template.span
          template.source.base.composites moduleEnvironment)
        let typeSource := {template.source with
          base := {template.source.base with composites}}
        let typeArguments := types.map fun (name, moduleType) => (name, moduleType.value)
        let specialized ← liftE (Noctium.Helpers.Specialization.specializeTypeWithEnvironment typeLimits
          typeSource typeArguments naturals template.value)
        let info : TypeInfo := {
          value := specialized.value
          environment := specialized.environment
          nominalUInt? := template.nominalUInt?
          nominalFieldPaths := template.nominalFieldPaths}
        liftE (validateNominalUInt template.span info.value info.nominalUInt?)
        liftE (validateNominalFieldPaths template.span info.value info.environment
          info.nominalFieldPaths)
        resolvedMember := {resolvedMember with typeInfo? := some info}
      resolvedMembers := resolvedMembers ++ [resolvedMember]
    let mut sourceExports : List (Nat × ResolvedSourceExport) := []
    for sourceMember in definition.members do
      if let some sourceExport := sourceMember.sourceExport? then
        let resolvedArguments ← sourceExport.arguments.mapM
          (fun argument => liftE (resolveArgument state.limits sourceExport.span types naturals argument))
        let sourceArguments := resolvedArguments.map Prod.fst
        let sourceTypeEnvironments := resolvedArguments.map Prod.snd
        let sourceKey : ModuleKey := {
          sourceName := sourceExport.program
          arguments := sourceArguments
          typeEnvironments := sourceTypeEnvironments}
        let _ ← liftE (keyEncodingSize state.limits sourceExport.span sourceKey)
        sourceExports := sourceExports ++ [(sourceMember.id, {
          program := sourceExport.program
          exportName := sourceExport.exportName
          arguments := sourceArguments
          typeEnvironments := sourceTypeEnvironments
          span := sourceExport.span})]
    let mut importedViews : List ImportedView := []
    for importSpec in definition.imports do
      let resolvedArguments ← importSpec.arguments.mapM
        (fun argument => liftE (resolveArgument state.limits importSpec.span types naturals argument))
      let childArguments := resolvedArguments.map Prod.fst
      let childTypeEnvironments := resolvedArguments.map Prod.snd
      let currentState ← get
      let targetName ← resolveImportTarget currentState importSpec.span key
        resolvedMembers importedViews importSpec.target
      let child ← instantiate importSpec.span targetName childArguments childTypeEnvironments
      let mut bindings : List ViewBinding := []
      for selection in importSpec.selections do
        let selectedExports := child.exports.filter (·.name == selection.sourceName)
        if selectedExports.isEmpty then
          liftE (fail selection.span
            s!"module '{sourceSpanName targetName}' does not export '{selection.sourceName}'")
        for candidate in selectedExports do
          let binding : ViewBinding := {
            name := selection.localName
            identity := candidate.identity
            kind := candidate.kind
            span := selection.span}
          unless bindings.any (fun prior =>
              prior.name == binding.name && prior.identity == binding.identity) do
            bindings := bindings ++ [binding]
      importedViews := importedViews ++ [{
        name := importSpec.viewName
        target := child.key
        members := bindings
        span := importSpec.span}]
    let currentState ← get
    liftE (validateModuleEntrypoints currentState key resolvedMembers
      importedViews definition.entrypoints)
    let mut exports : List ExportedMember := []
    for exportSpec in definition.exports do
      let resolved ← match exportSpec.target with
        | .localMember id => do
          let some sourceMember := resolvedMembers.find? (·.id == id)
            | liftE (fail exportSpec.span s!"unknown module member identity '{id}'")
          if sourceMember.visibility != .«public» then
            liftE (fail exportSpec.span s!"private module member '{sourceMember.name}' cannot be exported")
          pure [{
            name := exportSpec.name
            identity := memberIdentity key sourceMember
            kind := sourceMember.kind
            span := exportSpec.span}]
        | .importedMember viewName localName => do
          let some view := importedViews.find? (·.name == viewName)
            | liftE (fail exportSpec.span s!"unknown module import view '{viewName}'")
          let members := view.members.filter (·.name == localName)
          if members.isEmpty then
            liftE (fail exportSpec.span s!"module view '{viewName}' does not expose '{localName}'")
          pure (members.map fun binding => {
            name := exportSpec.name
            identity := binding.identity
            kind := binding.kind
            span := exportSpec.span})
      for resolvedMember in resolved do
        if exports.any (fun prior => prior.name == resolvedMember.name &&
            prior.identity == resolvedMember.identity) then
          liftE (fail exportSpec.span s!"duplicate module export identity '{resolvedMember.name}'")
        exports := exports ++ [resolvedMember]
    let moduleInstance : ModuleInstance := {
      key
      digest
      members := resolvedMembers
      sourceExports
      entrypoints := definition.entrypoints
      imports := importedViews
      exports
      span := definition.span}
    modify fun current => {
      current with
      active := current.active.filter (· != sourceName)
      instances := current.instances ++ [moduleInstance]}
    pure moduleInstance
end

/-- Expand one root module, reusing exact module specialization keys across all
selected import views. The result contains one instance per source identity and
ordered normalized argument list. -/
def expandWithLimits (limits : Limits) (registry : Registry) (sourceName : Name)
    (arguments : List SpecializationArgument) : Except Diagnostic Expansion := do
  let _ ← validateRegistry limits registry
  let _ ← nameEncodingSize {} limits.maxSourceDepth sourceName
  let some rootSource := lookupRegistered registry sourceName
    | fail {} s!"unknown root module '{sourceSpanName sourceName}'"
  let initial : ExpansionState := {registry, limits}
  let (root, state) ← (instantiate rootSource.definition.span sourceName arguments).run initial
  pure {root := root.key, instances := state.instances}

def expand (registry : Registry) (sourceName : Name)
    (arguments : List SpecializationArgument) : Except Diagnostic Expansion :=
  expandWithLimits {} registry sourceName arguments

end Noctium.Modules
