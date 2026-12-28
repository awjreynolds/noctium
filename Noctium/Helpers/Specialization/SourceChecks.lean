import Noctium.Helpers.SourceLimits
import Noctium.Helpers.Specialization.Session

namespace Noctium.Helpers.Specialization

open Noctium
open Noctium.Helpers.Specialization.Internal

inductive Internal.SourceNode where
  | typeExpr (value : GenericType)
  | natural (value : Natural)
  | argument (value : Argument)
  | term (value : Term)
  | statement (value : Statement)

private def boundedChildren (span : SourceSpan) (limit : Nat) (values : List SourceNode) :
    Except Diagnostic (List SourceNode) := do
  if values.length > limit then resource span "source nodes"
  pure values

def Internal.textLimit (span : SourceSpan) (value : String) : Except Diagnostic Unit := do
  if value.utf8ByteSize > 1024 then resource span "source text metadata"

private def spanLimit (span : SourceSpan) : Except Diagnostic Unit := do
  textLimit span span.file
  if span.line > 1000000000 || span.column > 1000000000 then
    resource span "source-span metadata"

private def sourceNodeMetadata (span : SourceSpan) : SourceNode → Except Diagnostic Unit
  | .natural (.parameter name) => textLimit span name
  | .typeExpr type => match type with
    | .parameter name | .enumeration name => textLimit span name
    | .structure id _ | .alias id _ => textLimit span id
    | _ => pure ()
  | .term term => match term with
    | .ref name | .witness name _ => textLimit span name
    | .witnessCall site name _ => do
      textLimit span site
      textLimit span name
      unless Helpers.validWitnessIdentifier site && Helpers.validWitnessIdentifier name do
        fail span "invalid typed witness site or provider identity"
    | .call target _ _ => do
      if target.scope > 18446744073709551615 || target.ordinal > 18446744073709551615 then
        resource span "declaration identity metadata"
    | .disclose sourceSpan _ | .at sourceSpan _ => spanLimit sourceSpan
    | .effect _ label _ => textLimit span label
    | .project _ (.field name) => textLimit span name
    | .project _ (.enumField variant field) => do
      textLimit span variant
      textLimit span field
    | _ => pure ()
  | .statement statement => match statement with
    | .bind name _ _ => textLimit span name
    | .forRange index _ _ _ => textLimit span index
    | .stage capability key _ _ => do
      textLimit span capability
      textLimit span key
    | _ => pure ()
  | .natural _ | .argument _ => pure ()

private def sourceChildren (limits : Limits) (span : SourceSpan) :
    SourceNode → Except Diagnostic (List SourceNode)
  | .natural (.literal _) | .natural (.parameter _) => pure []
  | .natural (.add left right) | .natural (.multiply left right) =>
    pure [.natural left, .natural right]
  | .argument (.type value) => pure [.typeExpr value]
  | .argument (.natural value) => pure [.natural value]
  | .typeExpr type => match type with
    | .unit | .native | .bool | .opaqueBytes | .opaqueString
    | .jubjubScalar | .jubjubPoint | .parameter _
    | .enumeration _ | .foreign _ => pure []
    | .uint maximum | .bytes maximum => pure [.natural maximum]
    | .tuple items => do
      if items.length > limits.maxSourceNodes then resource span "source nodes"
      pure (items.map SourceNode.typeExpr)
    | .structure _ arguments | .alias _ arguments => do
      if arguments.length > limits.maxTypeArguments then resource span "generic argument count"
      pure (arguments.map SourceNode.argument)
    | .vector length element => pure [.natural length, .typeExpr element]
  | .term term => match term with
    | .unit | .native _ | .bool _ | .ref _ | .foreignConstant .. => pure []
    | .uint maximum _ => pure [.natural maximum]
    | .binary _ left right | .boolAnd left right | .boolOr left right
    | .boolXor left right | .ult left right | .eq left right | .poseidon2 _ left right
    | .andThen left right | .orElse left right | .index left right =>
      pure [.term left, .term right]
    | .cast target value => pure [.typeExpr target, .term value]
    | .witness _ target => pure [.typeExpr target]
    | .disclose _ value | .project value _ | .effect _ _ value | .at _ value =>
      pure [.term value]
    | .curve _ arguments | .bytes _ arguments =>
      boundedChildren span limits.maxSourceNodes (arguments.map SourceNode.term)
    | .select condition yes no | .ite condition yes no => pure [.term condition, .term yes, .term no]
    | .call _ arguments values => do
      if arguments.length > limits.maxTypeArguments || values.length > limits.maxTypeArguments then
        resource span "call argument count"
      let argumentNodes := arguments.map SourceNode.argument
      let valueNodes := values.map SourceNode.term
      boundedChildren span limits.maxSourceNodes (argumentNodes ++ valueNodes)
    | .witnessCall _ _ arguments => do
      if arguments.length > limits.maxTypeArguments then resource span "call argument count"
      boundedChildren span limits.maxSourceNodes (arguments.map SourceNode.term)
    | .composite type leaves => do
      if leaves.length > limits.maxSourceNodes then resource span "source nodes"
      pure (SourceNode.typeExpr type :: leaves.map SourceNode.term)
  | .statement statement => match statement with
    | .bind _ type value => pure [.typeExpr type, .term value]
    | .evaluate value | .assert value => pure [.term value]
    | .return value => pure (value.toList.map SourceNode.term)
    | .branch condition yes no => do
      if yes.length + no.length > limits.maxSourceNodes then resource span "source nodes"
      let arms := (yes.map SourceNode.statement) ++ (no.map SourceNode.statement)
      pure (SourceNode.term condition :: arms)
    | .forRange _ start stop body => do
      if body.length + 2 > limits.maxSourceNodes then resource span "source nodes"
      pure ([SourceNode.natural start, SourceNode.natural stop] ++ body.map SourceNode.statement)
    | .stage _ _ type value => pure [.typeExpr type, .term value]
    | .emitEvent _ payload => pure [.term payload]
    | .claimShielded _ digest => pure [.term digest]
    | .claimContractCall address entryPointHash commitment =>
      boundedChildren span limits.maxSourceNodes
        [.term address, .term entryPointHash, .term commitment]

def Internal.scanNodes (limits : Limits) (span : SourceSpan) (available : Nat)
    (initial : List SourceNode) : Except Diagnostic Nat := go available 0 (initial.map (·, 1))
where
  go : Nat → Nat → List (SourceNode × Nat) → Except Diagnostic Nat
    | _, used, [] => pure used
    | 0, _, _ :: _ => resource span "source nodes"
    | fuel + 1, used, (node, depth) :: rest => do
      if depth > limits.maxSourceDepth then resource span "source depth"
      sourceNodeMetadata span node
      let children ← sourceChildren limits span node
      if children.length > fuel then resource span "source nodes"
      go fuel (used + 1) (children.map (·, depth + 1) ++ rest)

private def validateParameters (limits : Limits) (span : SourceSpan)
    (parameters : List TypeParameter) : Except Diagnostic Unit := do
  if parameters.length > limits.maxTypeArguments then resource span "generic parameter count"
  unless uniqueNames (parameters.map (·.name)) do fail span "duplicate Noctium generic parameter"
  for parameter in parameters do textLimit span parameter.name

def Internal.preflight (limits : Limits) (program : Program) :
    Except Diagnostic (List (DeclarationId × Nat) × List (Types.DeclId × Nat)) := do
  if limits.maxSpecializations > 256 || limits.maxTypeSpecializations > 256 ||
      limits.maxSourceNodes > 16384 ||
      limits.maxSourceDepth > 128 || limits.maxSpecializationDepth > 64 ||
      limits.maxExpandedNodes > 65536 || limits.maxTypeArguments > 64 ||
      limits.maxNaturalValue > ScalarPolicy.maxUint then
    resource {} "requested limits exceed hard policy"
  if program.declarations.length > 256 then resource {} "generic declarations"
  if program.structures.length + program.aliases.length + program.nominalAliases.length > Types.defaultLimits.maxDeclarations then
    resource {} "generic type declarations"
  if program.exports.length > ({} : Helpers.Limits).maxExports then resource {} "generic exports"
  if !program.base.declarations.isEmpty || !program.base.exports.isEmpty then
    fail {} "specialization base must contain only scopes and concrete composite declarations"
  if program.base.scopes.length > ({} : Helpers.Limits).maxScopes then resource {} "base helper scopes"
  match program.base.composites.validate Types.defaultLimits with
  | .ok _ => pure ()
  | .error diagnostic => fail diagnostic.span diagnostic.message
  for scope in program.base.scopes do
    if scope.id > 18446744073709551615 then resource {} "scope identity metadata"
    if scope.parent.any (· > 18446744073709551615) then resource {} "scope identity metadata"
    if scope.values.length > ({} : Helpers.Limits).maxParameters then
      resource {} "base helper scope bindings"
    unless uniqueNames scope.values do fail {} "duplicate helper scope value name"
    for name in scope.values do textLimit {} name
  unless uniqueNames (program.base.scopes.map (toString ∘ Scope.id)) do
    fail {} "duplicate helper scope identity"
  unless uniqueNames ((program.declarations.map (fun declaration =>
      s!"{declaration.id.scope}:{declaration.id.ordinal}"))) do
    fail {} "duplicate generic declaration identity"
  let genericTypeIds := program.structures.map (·.id) ++
    (program.aliases ++ program.nominalAliases).map (·.id)
  let baseTypeIds := program.base.composites.structures.map (·.id) ++
    program.base.composites.enumerations.map (·.id)
  unless uniqueNames (genericTypeIds ++ baseTypeIds) do
    fail {} "duplicate generic type declaration identity"
  unless uniqueNames (program.exports.map (·.name)) do fail {} "duplicate monomorphic helper entrypoint name"
  for declaration in program.declarations do
    spanLimit declaration.span
    textLimit declaration.span declaration.name
    if declaration.id.scope > 18446744073709551615 || declaration.id.ordinal > 18446744073709551615 then
      resource declaration.span "declaration identity metadata"
    if !program.base.scopes.any (·.id == declaration.id.scope) then
      fail declaration.span "unknown generic declaration scope"
    validateParameters limits declaration.span declaration.parameters
    if declaration.values.length > limits.maxTypeArguments then resource declaration.span "helper parameters"
    unless uniqueNames (declaration.values.map Prod.fst) do fail declaration.span "duplicate generic helper parameter"
    for (name, _) in declaration.values do textLimit declaration.span name
  let mut remaining := limits.maxSourceNodes
  let mut declarationCosts := []
  for declaration in program.declarations do
    if declaration.body.length > limits.maxSourceNodes then resource declaration.span "source nodes"
    let initial := (declaration.values.map fun (_, type) => SourceNode.typeExpr type) ++
      [SourceNode.typeExpr declaration.result] ++ declaration.body.map SourceNode.statement
    let used ← scanNodes limits declaration.span remaining initial
    remaining := remaining - used
    declarationCosts := (declaration.id, used) :: declarationCosts
  let mut structureCosts := []
  for declaration in program.structures do
    spanLimit declaration.span
    unless Types.validDeclId declaration.id do
      fail declaration.span s!"invalid generic struct identity '{declaration.id}'"
    textLimit declaration.span declaration.id
    validateParameters limits declaration.span declaration.parameters
    if declaration.fields.length > limits.maxSourceNodes then resource declaration.span "struct fields"
    unless uniqueNames (declaration.fields.map Prod.fst) do
      fail declaration.span "duplicate generic struct field"
    for (name, _) in declaration.fields do
      unless Types.validFieldName name do
        fail declaration.span s!"invalid generic struct field '{name}'"
      textLimit declaration.span name
    let initial := declaration.fields.map fun (_, type) => SourceNode.typeExpr type
    let used ← scanNodes limits declaration.span remaining initial
    remaining := remaining - used
    structureCosts := (declaration.id, used) :: structureCosts
  for declaration in program.aliases ++ program.nominalAliases do
    spanLimit declaration.span
    unless Types.validDeclId declaration.id do
      fail declaration.span s!"invalid generic alias identity '{declaration.id}'"
    textLimit declaration.span declaration.id
    validateParameters limits declaration.span declaration.parameters
    let used ← scanNodes limits declaration.span remaining [.typeExpr declaration.value]
    structureCosts := (declaration.id, used) :: structureCosts
    remaining := remaining - used
  for entry in program.exports do
    spanLimit entry.span
    textLimit entry.span entry.name
    if entry.inputs.length > limits.maxTypeArguments || entry.arguments.length > limits.maxTypeArguments then
      resource entry.span "export inputs or generic arguments"
    let initial := (entry.arguments.map SourceNode.argument) ++
      (entry.inputs.map fun input => SourceNode.typeExpr input.type)
    let used ← scanNodes limits entry.span remaining initial
    remaining := remaining - used
    for input in entry.inputs do
      spanLimit input.span
      textLimit input.span input.name
  pure (declarationCosts, structureCosts)

end Noctium.Helpers.Specialization
