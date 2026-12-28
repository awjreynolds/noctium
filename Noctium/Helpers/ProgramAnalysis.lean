import Noctium.Helpers.DeclarationChecks
import Noctium.Helpers.LoopExpansion

namespace Noctium.Helpers

open Noctium.Helpers.Internal

-- Compact checks the typed source's effects before eliminating empty loops.
-- Keep these summaries out of the graph used for runtime and native lowering.
private def checkSourcePurity (limits : Limits) (program : Program) : Except Diagnostic Unit := do
  let summaries ← program.declarations.mapM (checkDeclarationUnchecked limits program)
  let reachable ← reachableDeclarations limits
    (fun id => ((summaries.find? (·.id == id)).map (·.calls)).getD [])
    (program.exports.map (·.target))
  let pureDeclarations := program.declarations.filter fun declaration =>
    declaration.declaredPure && reachable.contains declaration.id
  if pureDeclarations.isEmpty then return
  let summaries := summaries.filter fun summary => reachable.contains summary.id
  let impure := (summaries.filter fun summary => summary.direct.any EffectKind.impure).map (·.id)
  let impureCallers ← reachableDeclarations limits
    (fun id => (summaries.filter fun summary => summary.calls.contains id).map (·.id))
    impure
  for declaration in pureDeclarations do
    if impureCallers.contains declaration.id then
      fail declaration.span s!"declared-pure helper '{declaration.name}' has transitive effects"

private def prepareProgramAndSizes (limits : Limits) (program : Program) :
    Except Diagnostic (Program × List (DeclarationId × SourceSize)) := do
  let sizes ← sourcePreflight limits program
  let expandedNodes ← expandedSourceNodeCount limits program
  if expandedNodes > limits.maxSourceNodes then resource {} "expanded source nodes"
  if program.declarations.any (fun declaration => bodyHasForRange declaration.body) then
    if program.declarations.any (·.declaredPure) &&
        program.declarations.any (fun declaration => bodyHasEmptyForRange declaration.body) then
      checkSourcePurity limits program
    else
      for declaration in program.declarations do
        if bodyHasForRange declaration.body then
          discard (checkDeclarationUnchecked limits program declaration)
    let originalSites ← program.declarations.mapM fun declaration =>
      witnessSites declaration.body limits.maxSourceNodes
    let initial : ExpansionState := {reservedSites := originalSites.flatten}
    let expandDeclarations : ExpansionM (List Declaration) := do
      program.declarations.mapM fun (declaration : Declaration) => do
        let body ← expandRangeBody program declaration.body
        pure {declaration with body}
    let (declarations, _) := expandDeclarations.run initial
    let prepared := {program with declarations}
    let sizes ← sourcePreflight limits prepared
    pure (prepared, ← accountRetainedLoopNodeCounts limits prepared sizes)
  else pure (program, sizes)

/-- Validate finite ranges. General loops expand into checked helper syntax.
Flat pure assertion sequences remain compact for ordered circuit-constraint
lowering. The weighted source budget and original body typing checks run first. -/
def prepareProgramWithLimits (limits : Limits) (program : Program) :
    Except Diagnostic Program :=
  (prepareProgramAndSizes limits program).map Prod.fst

def inferWithLimits (limits : Limits) (program : Program) (scope : Nat) (env : Environment)
    (span : SourceSpan) (value : Term) : Except Diagnostic TermInfo := do
  let program ← prepareProgramWithLimits limits program
  spanMetadata span
  discard (scanTerms limits span limits.maxSourceNodes [value])
  if env.length > limits.maxSourceNodes then resource span "type environment"
  for (name, _) in env do textMetadata name
  inferTerm limits.maxSourceDepth program scope env span value

def inferPartialWithLimits (limits : Limits) (program : Program) (scope : Nat)
    (env : PartialEnvironment) (span : SourceSpan) (value : Term) :
    Except Diagnostic (TermInfo (Option ResultType)) := do
  let program ← prepareProgramWithLimits limits program
  spanMetadata span
  discard (scanTerms limits span limits.maxSourceNodes [value])
  if env.length > limits.maxSourceNodes then resource span "type environment"
  for (name, _) in env do textMetadata name
  inferPartialTerm limits.maxSourceDepth program scope env span value

def infer (program : Program) (scope : Nat) (env : Environment) (span : SourceSpan)
    (value : Term) : Except Diagnostic TermInfo :=
  inferWithLimits {} program scope env span value

def checkDeclarationWithLimits (limits : Limits) (program : Program) (declaration : Declaration) :
    Except Diagnostic Summary := do
  let program ← prepareProgramWithLimits limits program
  discard (sourcePreflight limits {program with declarations := [declaration]})
  let declaration := (program.declarations.find? (·.id == declaration.id)).getD declaration
  checkDeclarationUnchecked limits program declaration

def checkPartialDeclarationWithLimits (limits : Limits) (program : Program)
    (declaration : Declaration) (env : PartialEnvironment) : Except Diagnostic Summary := do
  let candidate := {program with declarations := program.declarations ++ [declaration]}
  discard (sourcePreflight limits candidate)
  let expandedNodes ← expandedSourceNodeCount limits candidate
  if expandedNodes > limits.maxSourceNodes then resource declaration.span "expanded source nodes"
  let program ← prepareProgramWithLimits limits program
  if env.length > limits.maxSourceNodes then resource declaration.span "type environment"
  for (name, _) in env do textMetadata name
  checkDeclarationWithEnvironmentUnchecked limits program declaration env

def checkDeclaration (program : Program) (declaration : Declaration) : Except Diagnostic Summary :=
  checkDeclarationWithLimits {} program declaration

private structure AnalysisState where
  remaining : Nat
  cache : List Summary := []
  deriving Inhabited

private def saturatedAdd (limit left right : Nat) : Nat := min (limit + 1) (left + right)

/-- Cache summaries before another call site traverses the same callee. Keep
call-site multiplicity when adding expansion bounds, including duplicate edges. -/
private def summarize (limits : Limits) (summaries : List Summary)
    (sizes : List (DeclarationId × SourceSize)) (span : SourceSpan) (id : DeclarationId) :
    StateT AnalysisState (Except Diagnostic) Summary := go limits.maxCallDepth [] id
where
  go : Nat → List DeclarationId → DeclarationId → StateT AnalysisState (Except Diagnostic) Summary
    | fuel, stack, id => do
      let state ← get
      if state.remaining == 0 then liftM (resource span "call analysis steps")
      set {state with remaining := state.remaining - 1}
      if stack.contains id then liftM (fail span "reachable recursive helper call cycle")
      if let some cached := state.cache.find? (·.id == id) then
        if cached.callDepth > fuel then liftM (resource span "call depth")
        return cached
      match fuel with
      | 0 => liftM (resource span "call depth")
      | fuel + 1 =>
        let some summary := summaries.find? (·.id == id)
          | liftM (fail span "unknown helper call graph identity")
        let children ← summary.calls.mapM (go fuel (id :: stack))
        let direct := sizes.lookup id |>.getD {nodes := 0, depth := 0}
        let expandedNodes := children.foldl
          (fun count child => saturatedAdd limits.maxExpandedNodes count child.expandedNodes)
          direct.nodes
        if expandedNodes > limits.maxExpandedNodes then liftM (resource span "expanded nodes")
        let expandedDepth := saturatedAdd limits.maxExpandedDepth direct.depth
          ((children.map (·.expandedDepth)).foldl max 0)
        if expandedDepth > limits.maxExpandedDepth then liftM (resource span "expanded depth")
        let result := {summary with
          effects := (summary.direct ++ children.flatMap (·.effects)).eraseDups
          guarded := summary.guarded || children.any (·.guarded)
          expandedNodes
          expandedDepth
          callDepth := 1 + (children.map (·.callDepth)).foldl max 0}
        modify fun state => {state with cache := result :: state.cache}
        pure result

/-- Unreachable recursion is pruned before cycle/purity analysis. Every declared
signature and statement is still statically checked. -/
def analyzeWithLimits (limits : Limits) (program : Program) : Except Diagnostic (List Summary) := do
  let (program, sizes) ← prepareProgramAndSizes limits program
  unless uniqueNames (program.scopes.map (toString ∘ Scope.id)) do fail {} "duplicate helper scope identity"
  unless (program.declarations.map (·.id)).eraseDups.length == program.declarations.length do
    fail {} "duplicate helper declaration identity"
  unless uniqueNames (program.exports.map (·.name)) do fail {} "duplicate monomorphic helper entrypoint name"
  for scope in program.scopes do
    let mut next := scope.parent
    let mut seen := [scope.id]
    for _ in List.range (program.scopes.length + 1) do
      if let some id := next then
        if seen.contains id then fail {} "helper lexical scope cycle"
        let some parent := program.scopes.find? (·.id == id) | fail {} "unknown parent helper scope"
        seen := id :: seen
        next := parent.parent
  for declaration in program.declarations do
    unless program.scopes.any (·.id == declaration.id.scope) do fail declaration.span "unknown declaration scope"
  let summaries ← program.declarations.mapM (checkDeclarationUnchecked limits program)
  let mut state : AnalysisState := {remaining := limits.maxAnalysisSteps}
  for entry in program.exports do
    let declaration ← lookup program entry.target entry.span
    unless uniqueNames (entry.inputs.map (·.name)) do fail entry.span "duplicate helper entrypoint input"
    unless uniqueNames (entry.compositeInputs.map (·.name)) do fail entry.span "duplicate aggregate helper entrypoint input"
    let scalarNames := entry.inputs.map (·.name)
    if entry.compositeInputs.any (fun input => scalarNames.contains input.name) then
      fail entry.span "duplicate helper entrypoint input"
    for input in entry.inputs do liftError input.span (input.ty.validate Capabilities.crypto)
    for input in entry.compositeInputs do discard (checkedComposite program input.span input.type)
    let mut scalarInputs := entry.inputs
    let mut aggregateInputs := entry.compositeInputs
    let mut arguments := []
    for parameter in declaration.parameters do
      match declaration.parameterType parameter with
      | .scalar _ =>
        let some input := scalarInputs.head?
          | fail entry.span "helper entrypoint input signature mismatch"
        if let some nominal := declaration.nominalUIntParameters.lookup parameter.name then
          unless input.ty == .uint nominal.maximum do
            fail input.span "nominal UInt entrypoint input requires its declared bound"
        scalarInputs := scalarInputs.drop 1
        arguments := arguments ++ [.scalar input.ty]
      | .composite _ =>
        let some input := aggregateInputs.head?
          | fail entry.span "helper entrypoint input signature mismatch"
        aggregateInputs := aggregateInputs.drop 1
        arguments := arguments ++ [.composite input.type]
      | .unit =>
        let some input := aggregateInputs.head?
          | fail entry.span "helper entrypoint input signature mismatch"
        aggregateInputs := aggregateInputs.drop 1
        unless input.type == .unit do fail input.span "helper Unit input type mismatch"
        arguments := arguments ++ [.unit]
    unless compatible arguments declaration do
      fail entry.span "helper entrypoint input signature mismatch"
    unless scalarInputs.isEmpty && aggregateInputs.isEmpty do
      fail entry.span "helper entrypoint input signature mismatch"
    let (_, next) ← (summarize limits summaries sizes entry.span entry.target).run state
    state := next
  let mut results := []
  for summary in summaries do
    if let some result := state.cache.find? (·.id == summary.id) then
      let declaration ← lookup program summary.id {}
      if declaration.declaredPure && result.effects.any EffectKind.impure then
        fail declaration.span s!"declared-pure helper '{declaration.name}' has transitive effects"
      results := results ++ [result]
  pure results

def analyze (program : Program) : Except Diagnostic (List Summary) :=
  analyzeWithLimits {} program

/-- Resource-checked query closures avoid rescanning a whole program for each
node in another checked pass. Each standalone query retains local input caps. -/
structure Prepared where
  program : Program
  summaries : List Summary
  infer : Nat → Environment → SourceSpan → Term → Except Diagnostic TermInfo
  resolve : Nat → String → List ResultType → SourceSpan → Except Diagnostic Declaration

def prepareWithLimits (limits : Limits) (program : Program) : Except Diagnostic Prepared := do
  let program ← prepareProgramWithLimits limits program
  let summaries ← analyzeWithLimits limits program
  pure {
    program, summaries
    infer := fun scope env span value => do
      spanMetadata span
      discard (scanTerms limits span limits.maxSourceNodes [value])
      if env.length > limits.maxSourceNodes then resource span "type environment"
      for (name, _) in env do textMetadata name
      inferTerm limits.maxSourceDepth program scope env span value
    resolve := fun scope name arguments span => do
      spanMetadata span
      textMetadata name
      if arguments.length > limits.maxParameters then resource span "call arguments"
      resolveUnchecked program scope name arguments span
  }

end Noctium.Helpers
