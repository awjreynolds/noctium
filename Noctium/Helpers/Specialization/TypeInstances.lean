import Noctium.Helpers.Specialization.TypeIdentity

namespace Noctium.Helpers.Specialization

open Noctium
open Noctium.Helpers.Specialization.Internal

attribute [local instance] instInhabitedDiagnostic

private def checkNormalizedTypeSize (limits : Limits) (span : SourceSpan)
    (type : Types.CompositeType) : SpecializeM Unit := do
  let maxNodes := min limits.maxExpandedNodes Types.defaultLimits.maxLayoutNodes
  let _ ← liftM (consumeCompositeTypeNodes span maxNodes type)

private def naturalBounded (limits : Limits) (span : SourceSpan) (value : Nat) : SpecializeM Nat := do
  if value > limits.maxNaturalValue then
    liftM (resource span "natural argument value")
  pure value

def Internal.evalNatural (limits : Limits) (span : SourceSpan) (env : NaturalEnvironment)
    (value : Natural) : SpecializeM Nat := do
  let cap := limits.maxNaturalValue
  let rec go (fuel : Nat) (value : Natural) : SpecializeM Nat := do
    match fuel with
    | 0 => liftM (resource span "natural expression depth")
    | fuel + 1 => match value with
      | .literal value => naturalBounded limits span value
      | .parameter name =>
        match env.lookup name with
        | some value => naturalBounded limits span value
        | none => liftM (fail span s!"runtime generic argument '{name}' is not compile-time concrete")
      | .add left right => do
        let left ← go fuel left
        let right ← go fuel right
        if right > cap || left > cap - right then liftM (resource span "natural argument value")
        naturalBounded limits span (left + right)
      | .multiply left right => do
        let left ← go fuel left
        let right ← go fuel right
        if left != 0 && right > cap / left then liftM (resource span "natural argument value")
        naturalBounded limits span (left * right)
  go 128 value

namespace Internal

mutual
  partial def bindArguments (limits : Limits) (span : SourceSpan)
      (parameters : List TypeParameter) (arguments : List Argument)
      (types : TypeEnvironment) (naturals : NaturalEnvironment) :
      SpecializeM (List SpecializationArgument × TypeEnvironment × NaturalEnvironment) := do
    if parameters.length > limits.maxTypeArguments || arguments.length > limits.maxTypeArguments then
      liftM (resource span "generic argument count")
    unless parameters.length == arguments.length do
      liftM (fail span "Noctium specialization arity mismatch")
    let mut keyArguments := []
    -- Resolve actual arguments in the caller's lexical environment, then build
    -- a fresh environment for the declaration being instantiated. Carrying
    -- caller bindings into a zero-argument callee gives free generic names an
    -- accidental meaning and makes its structural cache key incomplete.
    let mut typeEnv : TypeEnvironment := []
    let mut naturalEnv : NaturalEnvironment := []
    for (parameter, argument) in parameters.zip arguments do
      match parameter.kind, argument with
      | .type, .type value => do
        let value ← normalizeType limits span types naturals value
        keyArguments := keyArguments ++ [.type value]
        typeEnv := (parameter.name, value) :: typeEnv
      | .natural, .natural value => do
        let value ← evalNatural limits span naturals value
        keyArguments := keyArguments ++ [.natural value]
        naturalEnv := (parameter.name, value) :: naturalEnv
      | _, _ => liftM (fail span s!"Noctium specialization kind mismatch for '{parameter.name}'")
    pure (keyArguments, typeEnv, naturalEnv)

  partial def normalizeType (limits : Limits) (span : SourceSpan)
      (types : TypeEnvironment) (naturals : NaturalEnvironment)
      (value : GenericType) : SpecializeM Types.CompositeType := do
    let source := (← get).source
    let rec go (fuel : Nat) (value : GenericType) : SpecializeM Types.CompositeType := do
      match fuel with
      | 0 => liftM (resource span "type substitution depth")
      | fuel + 1 => match value with
        | .unit => pure .unit
        | .native => pure (.scalar .native)
        | .bool => pure (.scalar .bool)
        | .opaqueBytes => pure (.scalar .opaqueBytes)
        | .opaqueString => pure (.scalar .opaqueString)
        | .jubjubScalar => pure (.scalar .jubjubScalar)
        | .jubjubPoint => pure (.scalar .jubjubPoint)
        | .foreign kind => pure (.scalar (.foreign kind))
        | .uint maximum => do
          let maximum ← evalNatural limits span naturals maximum
          liftError span (ScalarPolicy.validate (.uint maximum))
          pure (.scalar (.uint maximum))
        | .parameter name =>
          match types.lookup name with
          | some value => pure value
          | none => liftM (fail span s!"runtime generic argument '{name}' is not compile-time concrete")
        | .tuple items => .tuple <$> items.mapM (go fuel)
        | .enumeration id => pure (.enumeration id)
        | .bytes length => .bytes <$> evalNatural limits span naturals length
        | .vector length element => do
          let length ← evalNatural limits span naturals length
          let element ← go fuel element
          pure (.vector length element)
        | .structure id arguments => do
          if let some declaration := findStructure source id then
            let (keyArguments, typeEnv, naturalEnv) ← bindArguments limits declaration.span
              declaration.parameters arguments types naturals
            instantiateStructure limits declaration keyArguments typeEnv naturalEnv
          else if arguments.isEmpty && source.base.composites.structures.any (·.id == id) then
            pure (.structure id)
          else
            liftM (fail span s!"unknown generic struct declaration '{id}'")
        | .alias id arguments => do
          let some declaration := findAlias source id
            | liftM (fail span s!"unknown generic type alias '{id}'")
          let (keyArguments, typeEnv, naturalEnv) ← bindArguments limits declaration.span
            declaration.parameters arguments types naturals
          let state ← get
          if source.nominalAliases.any (·.id == id) then
            let wrapper : Structure := {
              id, parameters := declaration.parameters,
              fields := [("value", declaration.value)], span := declaration.span}
            let type ← instantiateStructure limits wrapper keyArguments typeEnv naturalEnv
            let some underlying := (← get).aliasValue? type | liftM (fail span "invalid nominal aggregate")
            let .composite _ := resultType underlying
              | liftM (fail span "nominal aggregate aliases require a composite type")
            return type
          let cacheKey := (id, keyArguments)
          if let some value := state.aliasCache.lookup cacheKey then
            pure value
          else if state.activeAliases.contains id then
            liftM (fail declaration.span s!"Noctium specialization type-alias cycle at '{id}'")
          else
            let activeTypeSpecializations := state.aliasCache.length +
              state.structureCache.length + state.activeAliases.length
            if activeTypeSpecializations >= limits.maxTypeSpecializations then
              liftM (resource declaration.span "type-alias specialization count")
            if state.activeAliases.length + state.activeStructures.length >=
                limits.maxSpecializationDepth then
              liftM (resource declaration.span "generic type substitution depth")
            modify fun state => {state with activeAliases := id :: state.activeAliases}
            let value ← normalizeType limits declaration.span typeEnv naturalEnv declaration.value
            modify fun state => {state with
              activeAliases := state.activeAliases.filter (· != id)
              aliasCache := (cacheKey, value) :: state.aliasCache}
            pure value
    let result ← go 128 value
    checkNormalizedTypeSize limits span result
    pure result

  private partial def instantiateStructure (limits : Limits) (declaration : Structure)
      (arguments : List SpecializationArgument) (types : TypeEnvironment)
      (naturals : NaturalEnvironment) : SpecializeM Types.CompositeType := do
    let sourceKey := (declaration.id, arguments)
    let state ← get
    if state.activeStructures.contains declaration.id then
      liftM (fail declaration.span s!"Noctium specialization type cycle at struct '{declaration.id}'")
    if let some id := state.structureCache.lookup sourceKey then
      return .structure id
    let activeTypeSpecializations := state.structureCache.length +
      state.aliasCache.length + state.activeAliases.length
    if activeTypeSpecializations >= limits.maxTypeSpecializations then
      liftM (resource declaration.span "struct specialization count")
    if state.activeStructures.length + state.activeAliases.length >=
        limits.maxSpecializationDepth then
      liftM (resource declaration.span "generic type substitution depth")
    let retainedDeclarations := state.source.base.composites.structures.length +
      state.source.base.composites.enumerations.length + state.structures.length
    if retainedDeclarations >= Types.defaultLimits.maxDeclarations then
      liftM (resource declaration.span "retained composite declaration count")
    let baseLayoutNodes := state.source.base.composites.structures.foldl
        (fun count item => count + 1 + item.fields.length) 0 +
      state.source.base.composites.enumerations.foldl (fun count item =>
        count + 1 + item.variants.length +
          item.variants.foldl (fun fields variant => fields + variant.fields.length) 0) 0
    let generatedLayoutNodes := state.structures.foldl
      (fun count item => count + 1 + item.fields.length) 0
    let layoutCost := 1 + declaration.fields.length
    if baseLayoutNodes + generatedLayoutNodes > Types.defaultLimits.maxLayoutNodes - layoutCost then
      liftM (resource declaration.span "retained composite layout nodes")
    let source ← get
    let cloneCost := source.structureCosts.lookup declaration.id |>.getD declaration.fields.length
    if source.expandedNodes + cloneCost > limits.maxExpandedNodes then
      liftM (resource declaration.span "expanded nodes before struct specialization")
    if declaration.fields.length > limits.maxSourceNodes then
      liftM (resource declaration.span "struct fields")
    let id ← generatedTypeId declaration.span declaration.id arguments
    let state ← get
    if let some (_, priorKey) := state.nominalIds.find? (·.1 == id) then
      unless priorKey == sourceKey do
        liftM (fail declaration.span "Noctium generated nominal identity collision")
    if (state.source.base.composites.structures.any (·.id == id)) ||
        (state.source.base.composites.enumerations.any (·.id == id)) then
      liftM (fail declaration.span "Noctium generated nominal identity collides with a source declaration")
    modify fun state => {state with
      activeStructures := declaration.id :: state.activeStructures
      nominalIds := (id, sourceKey) :: state.nominalIds
      structureCache := (sourceKey, id) :: state.structureCache
      expandedNodes := state.expandedNodes + cloneCost}
    let mut fields := []
    for (name, fieldType) in declaration.fields do
      let type ← normalizeType limits declaration.span types naturals fieldType
      fields := fields ++ [{name, type, span := declaration.span : Types.Field}]
    modify fun state => {state with
      activeStructures := state.activeStructures.filter (· != declaration.id)
      structures := {id, fields, span := declaration.span : Types.StructDecl} :: state.structures}
    pure (.structure id)
end

end Internal

end Noctium.Helpers.Specialization
