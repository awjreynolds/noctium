import Noctium.Helpers.AggregateLayout
import Noctium.Helpers.LoopPatterns

namespace Noctium.Helpers

open Noctium.Helpers.Internal

private def termMetadata : Term → Except Diagnostic Unit
  | .ref name | .call name _ | .witness name _ | .effect _ name _ => textMetadata name
  | .castNominalUInt target _ => textMetadata target.name
  | .castNominalField target _ => textMetadata target
  | .witnessCall site name _ => do
    unless validWitnessIdentifier site && validWitnessIdentifier name do
      fail {} "invalid typed witness site or provider identity"
  | .at span _ | .disclose span _ => spanMetadata span
  | .project _ (.field name) => textMetadata name
  | .project _ (.enumField variant name) => do textMetadata variant; textMetadata name
  | _ => pure ()

private def statementMetadata : Statement → Except Diagnostic Unit
  | .bind name _ _ => textMetadata name
  | .forRange index _ _ _ => textMetadata index
  | .stage capability key _ _ => do textMetadata capability; textMetadata key
  | .readCell state destination _ => do textMetadata state; textMetadata destination
  | .writeCell state _ _ => textMetadata state
  | .readMap state destination _ _ _ | .readMember state destination _ _ _ =>
    do textMetadata state; textMetadata destination
  | .writeMap state _ _ _ _ => textMetadata state
  | _ => pure ()

def Internal.statementTerms : Statement → List Term
  | .bind _ _ value | .evaluate value | .assert value _ | .stage _ _ _ value => [value]
  | .writeCell _ _ value => [value]
  | .readCell .. => []
  | .readMap _ _ _ _ key | .readMember _ _ _ _ key => [key]
  | .writeMap _ _ _ key value => [key, value]
  | .emitEvent _ payload => [payload]
  | .claimContractCall address entryPointHash commitment =>
    [address, entryPointHash, commitment]
  | .claimShielded _ digest => [digest]
  | .branch condition _ _ => [condition]
  | .return value => value.toList
  | .forRange .. => []

def Internal.checkLedgerSchema (span : SourceSpan) (ledger : List StateDecl) : Except Diagnostic Unit := do
  unless uniqueNames (ledger.map (·.name)) do fail span "duplicate helper ledger declaration"
  for state in ledger do
    textMetadata state.name
    match state.kind with
    | .cell ty =>
      liftError state.span (ty.validate Capabilities.source)
    | .map keyTy valueTy => do
      liftError state.span (keyTy.validate Capabilities.source)
      liftError state.span (valueTy.validate Capabilities.source)
    | .tree schema => liftError state.span (schema.validate Capabilities.source)
    | .merkleTree depth | .historicMerkleTree depth =>
      unless 2 ≤ depth && depth ≤ 32 do
        fail state.span "MerkleTree depth must be between 2 and 32"
    | .opaqueString =>
      unless state.sealed do fail state.span "OpaqueString state must be sealed"

/-- Traverse syntax with a bounded work list before invoking recursive passes. -/
def Internal.scanTerms (limits : Limits) (span : SourceSpan) (available : Nat)
    (terms : List Term) : Except Diagnostic (Nat × Nat) := go available 0 0 (terms.map (·, 1))
where
  go : Nat → Nat → Nat → List (Term × Nat) → Except Diagnostic (Nat × Nat)
    | _, used, deepest, [] => pure (used, deepest)
    | 0, _, _, _ :: _ => resource span "source nodes"
    | fuel + 1, used, deepest, (term, depth) :: rest => do
      if depth > limits.maxSourceDepth then resource span "source depth"
      termMetadata term
      let children ← match term with
        | .binary _ a b | .boolAnd a b | .boolOr a b | .boolXor a b
        | .ult a b | .eq a b | .poseidon2 _ a b | .andThen a b | .orElse a b => pure [a, b]
        | .cast _ value | .castNominalUInt _ value | .castNominalField _ value | .disclose _ value | .effect _ _ value | .at _ value
        | .project value _ | .bytesAt value _ => pure [value]
        | .composite _ leaves => pure leaves
        | .index value index => pure [value, index]
        | .select c a b | .ite c a b => pure [c, a, b]
        | .call _ arguments | .witnessCall _ _ arguments => do
          if arguments.length > limits.maxParameters then resource span "call arguments"
          pure arguments
        | .curve operation arguments => do
          validateCurveArity span operation arguments
          if arguments.length > curveArgumentLimit limits operation then resource span "curve arguments"
          pure arguments
        | .bytes operation arguments => do
          if arguments.length > byteArgumentLimit limits operation then resource span "byte operation arguments"
          pure arguments
        | _ => pure []
      go fuel (used + 1) (max deepest depth) (children.map (·, depth + 1) ++ rest)

inductive Internal.SourceNode where
  | term (value : Term)
  | statement (value : Statement)

/-- Branch bodies share the source budget, including inactive and post-return syntax. -/
private def scanBody (limits : Limits) (span : SourceSpan) (available : Nat)
    (body : List Statement) : Except Diagnostic (Nat × Nat × Nat) :=
  if body.length > available then resource span "source nodes"
  else go available 0 0 0 (body.map fun value => (SourceNode.statement value, 0))
where
  go : Nat → Nat → Nat → Nat → List (SourceNode × Nat) → Except Diagnostic (Nat × Nat × Nat)
    | _, used, statements, deepest, [] => pure (used, statements, deepest)
    | 0, _, _, _, _ :: _ => resource span "source nodes"
    | fuel + 1, used, statements, deepest, (node, depth) :: rest => do
      if depth > limits.maxSourceDepth then resource span "source depth"
      let (children, statements) ← match node with
        | .statement value => do
          statementMetadata value
          let terms := (statementTerms value).map SourceNode.term
          let arms ← match value with
            | .branch _ yes no => do
              if yes.length + no.length > fuel then resource span "source nodes"
              pure ((yes ++ no).map SourceNode.statement)
            | .forRange index start stop body => do
              discard (validateRangeBounds span index start stop)
              if body.length > fuel then resource span "source nodes"
              pure (body.map SourceNode.statement)
            | _ => pure []
          pure (terms ++ arms, statements + 1)
        | .term value => do
          termMetadata value
          let terms ← match value with
            | .binary _ a b | .boolAnd a b | .boolOr a b | .boolXor a b
            | .ult a b | .eq a b | .poseidon2 _ a b | .andThen a b | .orElse a b => pure [a, b]
            | .cast _ value | .castNominalUInt _ value | .castNominalField _ value | .disclose _ value | .effect _ _ value | .at _ value
            | .project value _ | .bytesAt value _ => pure [value]
            | .composite _ leaves => pure leaves
            | .index value index => pure [value, index]
            | .select c a b | .ite c a b => pure [c, a, b]
            | .call _ arguments | .witnessCall _ _ arguments => do
              if arguments.length > limits.maxParameters then resource span "call arguments"
              pure arguments
            | .curve operation arguments => do
              validateCurveArity span operation arguments
              if arguments.length > curveArgumentLimit limits operation then resource span "curve arguments"
              pure arguments
            | .bytes operation arguments => do
              if arguments.length > byteArgumentLimit limits operation then resource span "byte operation arguments"
              pure arguments
            | _ => pure []
          pure (terms.map SourceNode.term, statements)
      go fuel (used + 1) statements (max deepest depth)
        (children.map (·, depth + 1) ++ rest)

structure Internal.SourceSize where
  nodes : Nat
  depth : Nat

def Internal.witnessSites (body : List Statement) (fuel : Nat) : Except Diagnostic (List String) :=
  go fuel (body.map SourceNode.statement) []
where
  go : Nat → List SourceNode → List String → Except Diagnostic (List String)
    | _, [], sites => pure sites
    | 0, _ :: _, _ => resource {} "typed witness site traversal"
    | fuel + 1, node :: rest, sites => do
      match node with
      | .statement statement =>
        let children := (statementTerms statement).map SourceNode.term
        let arms := match statement with
          | .branch _ yes no => (yes ++ no).map SourceNode.statement
          | .forRange _ _ _ body => body.map SourceNode.statement
          | _ => []
        go fuel (children ++ arms ++ rest) sites
      | .term term =>
        if let .curve operation arguments := term then
          validateCurveArity {} operation arguments
          if arguments.length > curveArgumentLimit ({} : Limits) operation then
            resource {} "curve arguments"
        let (children, site) := match term with
          | .witnessCall site _ arguments => (arguments, some site)
          | .call _ arguments | .composite _ arguments => (arguments, none)
          | .curve _ arguments => (arguments, none)
          | .bytes _ arguments => (arguments, none)
          | .binary _ a b | .boolAnd a b | .boolOr a b | .boolXor a b
            | .ult a b | .eq a b | .poseidon2 _ a b | .andThen a b | .orElse a b
          | .index a b => ([a, b], none)
          | .cast _ value | .castNominalUInt _ value | .castNominalField _ value | .disclose _ value | .effect _ _ value | .at _ value
          | .project value _ | .bytesAt value _ => ([value], none)
          | .select c a b | .ite c a b => ([c, a, b], none)
          | _ => ([], none)
        let sites ← match site with
          | none => pure sites
          | some site => do
            if sites.contains site then fail {} "duplicate typed witness site in helper declaration"
            pure (site :: sites)
        go fuel (children.map SourceNode.term ++ rest) sites

def Internal.sourcePreflight (limits : Limits) (program : Program) :
    Except Diagnostic (List (DeclarationId × SourceSize)) := do
  validateLimits limits
  if program.ledger.length > limits.maxDeclarations then resource {} "ledger declarations"
  if program.nominalUIntCells.length > limits.maxDeclarations then resource {} "nominal UInt cells"
  unless uniqueNames (program.nominalUIntCells.map Prod.fst) do fail {} "duplicate nominal UInt Cell"
  if program.nominalFieldCells.length > limits.maxDeclarations then resource {} "nominal Field cells"
  unless uniqueNames (program.nominalFieldCells.map Prod.fst) do fail {} "duplicate nominal Field Cell"
  for (name, nominal) in program.nominalFieldCells do
    let some declaration := program.ledger.find? (·.name == name)
      | fail {} s!"unknown nominal Field Cell '{name}'"
    let .cell ty := declaration.kind
      | fail {} s!"nominal Field state '{name}' is not a scalar Cell"
    unless ty == .native do fail {} s!"nominal Field Cell '{name}' must use Native storage"
    textMetadata nominal
    unless validWitnessIdentifier nominal do fail {} "invalid nominal Field identity"
  if program.nominalUIntMaps.length > limits.maxDeclarations then resource {} "nominal UInt Maps"
  unless uniqueNames (program.nominalUIntMaps.map Prod.fst) do fail {} "duplicate nominal UInt Map"
  for (name, nominalMap) in program.nominalUIntMaps do
    let some declaration := program.ledger.find? (·.name == name)
      | fail {} s!"unknown nominal UInt Map '{name}'"
    let .map keyTy valueTy := declaration.kind
      | fail {} s!"nominal UInt state '{name}' is not a direct Map"
    for (nominal, ty) in [(nominalMap.key, keyTy), (nominalMap.value, valueTy)] do
      if let some nominal := nominal then
        textMetadata nominal.name
        if nominal.name.isEmpty then fail {} "nominal UInt identity is empty"
        liftError {} (ScalarPolicy.validate (.uint nominal.maximum))
        unless ty == .uint nominal.maximum do
          fail {} s!"nominal UInt Map '{name}' type mismatch"
  if program.nominalFieldMapKeys.length > limits.maxDeclarations then resource {} "nominal Field Map keys"
  unless uniqueNames (program.nominalFieldMapKeys.map Prod.fst) do
    fail {} "duplicate nominal Field Map key"
  for (name, nominal) in program.nominalFieldMapKeys do
    let some declaration := program.ledger.find? (·.name == name)
      | fail {} s!"unknown nominal Field Map '{name}'"
    let .map keyTy _ := declaration.kind
      | fail {} s!"nominal Field state '{name}' is not a direct Map"
    unless keyTy == .native do fail {} s!"nominal Field Map key '{name}' must use Native storage"
    textMetadata nominal
    unless validWitnessIdentifier nominal do fail {} "invalid nominal Field identity"
  if program.nominalFieldMapValues.length > limits.maxDeclarations then resource {} "nominal Field Map values"
  unless uniqueNames (program.nominalFieldMapValues.map Prod.fst) do
    fail {} "duplicate nominal Field Map value"
  for (name, nominal) in program.nominalFieldMapValues do
    let some declaration := program.ledger.find? (·.name == name)
      | fail {} s!"unknown nominal Field Map '{name}'"
    let .map _ valueTy := declaration.kind
      | fail {} s!"nominal Field state '{name}' is not a direct Map"
    unless valueTy == .native do fail {} s!"nominal Field Map value '{name}' must use Native storage"
    textMetadata nominal
    unless validWitnessIdentifier nominal do fail {} "invalid nominal Field identity"
  checkLedgerSchema {} program.ledger
  if program.declarations.length > limits.maxDeclarations then resource {} "declarations"
  if program.scopes.length > limits.maxScopes then resource {} "scopes"
  if program.exports.length > limits.maxExports then resource {} "exports"
  if program.witnesses.length > 32 then resource {} "typed witness declarations"
  unless uniqueNames (program.witnesses.map (·.name)) do fail {} "duplicate typed witness declaration"
  for signature in program.witnesses do
    spanMetadata signature.span
    unless validWitnessIdentifier signature.name && validWitnessIdentifier signature.operation &&
        signature.operation.endsWith ".v1" && validWitnessIdentifier signature.capability do
      fail signature.span "invalid typed witness operation or capability identity"
    if signature.operation == "private_state.stage.v1" || signature.operation == "private_state.compare_exchange.v1" then
      fail signature.span "private staging and commit operations require the controlled journal lifecycle"
    if signature.operation == "private_state.read.v1" then
      let some key := signature.privateKey | fail signature.span "private state reads require an explicit source key"
      unless !key.isEmpty && key.utf8ByteSize ≤ 128 && !key.startsWith "/" && !key.endsWith "/" &&
          (key.splitOn "/").all (fun part => validWitnessIdentifier part && part != "." && part != "..") &&
          signature.parameters.isEmpty do
        fail signature.span "invalid typed private-state read key or arguments"
    else if signature.privateKey.isSome then fail signature.span "only private-state reads accept a source key"
    if signature.parameters.length > limits.maxParameters then resource signature.span "typed witness arguments"
    unless uniqueNames (signature.parameters.map (·.name)) do fail signature.span "duplicate typed witness argument"
    for parameter in signature.parameters do
      unless validWitnessIdentifier parameter.name do fail signature.span "invalid typed witness argument name"
      validateResultType program signature.span parameter.type
    validateResultType program signature.span signature.result
  for scope in program.scopes do
    if scope.id > 18446744073709551615 then resource {} "declaration identity metadata"
    if scope.values.length > limits.maxParameters then resource {} "scope bindings"
    for name in scope.values do textMetadata name
  for entry in program.exports do
    textMetadata entry.name
    spanMetadata entry.span
    if entry.target.scope > 18446744073709551615 || entry.target.ordinal > 18446744073709551615 then
      resource {} "declaration identity metadata"
    if entry.inputs.length > limits.maxParameters then resource entry.span "entry inputs"
    if entry.inputs.length + entry.compositeInputs.length > limits.maxParameters then resource entry.span "entry inputs"
    for input in entry.inputs do
      textMetadata input.name
      spanMetadata input.span
    for input in entry.compositeInputs do
      textMetadata input.name
      spanMetadata input.span
      discard (checkedComposite program input.span input.type)
  let mut available := limits.maxSourceNodes
  let mut sizes := []
  for declaration in program.declarations do
    textMetadata declaration.name
    spanMetadata declaration.span
    if declaration.id.scope > 18446744073709551615 || declaration.id.ordinal > 18446744073709551615 then
      resource {} "declaration identity metadata"
    if declaration.parameters.length > limits.maxParameters then resource declaration.span "parameters"
    if declaration.nominalUIntParameters.length > declaration.parameters.length then
      fail declaration.span "nominal UInt parameter metadata exceeds the parameter count"
    for parameter in declaration.parameters do textMetadata parameter.name
    unless uniqueNames (declaration.compositeParameters.map Prod.fst) do
      fail declaration.span "duplicate composite helper parameter type"
    for (name, type) in declaration.compositeParameters do
      textMetadata name
      unless declaration.parameters.any (·.name == name) do
        fail declaration.span s!"composite helper type for unknown parameter '{name}'"
      validateResultType program declaration.span (.composite type)
    for parameter in declaration.parameters do
      validateResultType program declaration.span (declaration.parameterType parameter)
    validateResultType program declaration.span declaration.result
    let (nodes, statements, depth) ← scanBody limits declaration.span available declaration.body
    discard (witnessSites declaration.body limits.maxSourceNodes)
    available := available - nodes
    let repeatedWitnessDepthSavings := flatWitnessCallDepthSavings program declaration.body
    let iterationSavings := iterationDepthSavings declaration.body
    sizes := (declaration.id, {
      nodes := 3 * (nodes + declaration.parameters.length + 2)
      depth := 3 * (statements - repeatedWitnessDepthSavings - iterationSavings + depth +
        declaration.parameters.length + 2)}) :: sizes
  pure sizes

/-- Public admission result for source syntax and resource limits. -/
def syntacticPreflight (limits : Limits) (program : Program) : Except Diagnostic Unit := do
  (sourcePreflight limits program).map fun _ => ()

end Noctium.Helpers
