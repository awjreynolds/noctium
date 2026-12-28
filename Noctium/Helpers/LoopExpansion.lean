import Noctium.Helpers.SourceChecks

namespace Noctium.Helpers

open Noctium.Helpers.Internal

partial def Internal.bodyHasForRange : List Statement → Bool
  | [] => false
  | .forRange _ _ _ _ :: _ => true
  | .branch _ yes no :: rest =>
    bodyHasForRange yes || bodyHasForRange no || bodyHasForRange rest
  | _ :: rest => bodyHasForRange rest

partial def Internal.bodyHasEmptyForRange : List Statement → Bool
  | [] => false
  | .forRange _ start stop body :: rest =>
    start == stop || bodyHasEmptyForRange body || bodyHasEmptyForRange rest
  | .branch _ yes no :: rest =>
    bodyHasEmptyForRange yes || bodyHasEmptyForRange no || bodyHasEmptyForRange rest
  | _ :: rest => bodyHasEmptyForRange rest

private def traversalTermChildren : Term → List Term
  | .binary _ left right | .boolAnd left right | .boolOr left right | .boolXor left right
  | .ult left right | .eq left right | .poseidon2 _ left right | .andThen left right | .orElse left right => [left, right]
  | .cast _ value | .castNominalUInt _ value | .castNominalField _ value | .disclose _ value | .effect _ _ value | .at _ value
  | .project value _ | .bytesAt value _ => [value]
  | .select condition yes no | .ite condition yes no => [condition, yes, no]
  | .witnessCall _ _ arguments | .call _ arguments | .composite _ arguments
  | .curve _ arguments | .bytes _ arguments => arguments
  | .index value index => [value, index]
  | _ => []

private def saturatedMultiply (limit left right : Nat) : Nat :=
  min (limit + 1) (left * right)

private def saturatedSourceAdd (limit left right : Nat) : Nat :=
  min (limit + 1) (left + right)

/-- Count the compiler-owned expansion without constructing any copies. Every
generated iteration costs four source nodes for its branch, condition, index
binding and index value, plus the expanded body. -/
def Internal.expandedSourceNodeCount (limits : Limits) (program : Program) :
    Except Diagnostic Nat :=
  go limits.maxSourceNodes 0
    (program.declarations.flatMap fun declaration =>
      declaration.body.map fun statement => (SourceNode.statement statement, 1))
where
  go : Nat → Nat → List (SourceNode × Nat) → Except Diagnostic Nat
    | _, count, [] => pure count
    | 0, _, _ :: _ => resource {} "expanded source traversal"
    | fuel + 1, count, (node, multiplier) :: rest => do
      let cap := limits.maxSourceNodes
      match node with
      | .statement statement =>
        match statement with
        | .forRange index start stop body => do
          let iterations ← validateRangeBounds {} index start stop
          let copies := saturatedMultiply cap multiplier iterations
          let count := saturatedSourceAdd cap count (saturatedMultiply cap copies 4)
          let children := body.map fun child => (SourceNode.statement child, copies)
          go fuel count (children ++ rest)
        | _ =>
          let count := saturatedSourceAdd cap count multiplier
          let terms := (statementTerms statement).map fun term => (SourceNode.term term, multiplier)
          let arms := match statement with
            | .branch _ yes no => (yes ++ no).map fun child => (SourceNode.statement child, multiplier)
            | _ => []
          go fuel count (terms ++ arms ++ rest)
      | .term term =>
        let count := saturatedSourceAdd cap count multiplier
        let children := (traversalTermChildren term).map fun child => (SourceNode.term child, multiplier)
        go fuel count (children ++ rest)

def Internal.accountRetainedLoopNodeCounts (limits : Limits) (program : Program)
    (sizes : List (DeclarationId × SourceSize)) :
    Except Diagnostic (List (DeclarationId × SourceSize)) := do
  sizes.mapM fun (id, size) => do
    let some declaration := program.declarations.find? (·.id == id)
      | fail {} "unknown retained-loop source size declaration"
    if bodyHasForRange declaration.body then do
      let expandedNodes ← expandedSourceNodeCount limits
        {program with declarations := [declaration]}
      pure (id, {size with nodes := 3 * (expandedNodes + declaration.parameters.length + 2)})
    else
      pure (id, size)

structure Internal.ExpansionState where
  reservedSites : List String
  nextSite : Nat := 0

abbrev Internal.ExpansionM := StateM ExpansionState

private def freshLoopWitnessSite : ExpansionM String := do
  let mut selected : Option String := none
  while selected.isNone do
    let state ← get
    let candidate := "noctium.loop.call." ++ toString state.nextSite
    set {state with nextSite := state.nextSite + 1}
    if validWitnessIdentifier candidate && !state.reservedSites.contains candidate then
      modify fun current => {current with reservedSites := candidate :: current.reservedSites}
      selected := some candidate
  pure (selected.getD "noctium.loop.call.0")

private partial def freshenTermWitnessSites (term : Term) : ExpansionM Term := do
  match term with
  | .binary operation left right =>
    return .binary operation (← freshenTermWitnessSites left) (← freshenTermWitnessSites right)
  | .boolAnd left right => return .boolAnd (← freshenTermWitnessSites left) (← freshenTermWitnessSites right)
  | .boolOr left right => return .boolOr (← freshenTermWitnessSites left) (← freshenTermWitnessSites right)
  | .boolXor left right => return .boolXor (← freshenTermWitnessSites left) (← freshenTermWitnessSites right)
  | .ult left right => return .ult (← freshenTermWitnessSites left) (← freshenTermWitnessSites right)
  | .eq left right => return .eq (← freshenTermWitnessSites left) (← freshenTermWitnessSites right)
  | .cast target value => return .cast target (← freshenTermWitnessSites value)
  | .castNominalUInt target value =>
    return .castNominalUInt target (← freshenTermWitnessSites value)
  | .castNominalField target value =>
    return .castNominalField target (← freshenTermWitnessSites value)
  | .disclose span value => return .disclose span (← freshenTermWitnessSites value)
  | .select condition yes no =>
    return .select (← freshenTermWitnessSites condition) (← freshenTermWitnessSites yes)
      (← freshenTermWitnessSites no)
  | .ite condition yes no =>
    return .ite (← freshenTermWitnessSites condition) (← freshenTermWitnessSites yes)
      (← freshenTermWitnessSites no)
  | .andThen left right => return .andThen (← freshenTermWitnessSites left) (← freshenTermWitnessSites right)
  | .orElse left right => return .orElse (← freshenTermWitnessSites left) (← freshenTermWitnessSites right)
  | .witnessCall _site name arguments => do
    let site ← freshLoopWitnessSite
    return .witnessCall site name (← arguments.mapM freshenTermWitnessSites)
  | .poseidon2 domain left right =>
    return .poseidon2 domain (← freshenTermWitnessSites left) (← freshenTermWitnessSites right)
  | .curve operation arguments => return .curve operation (← arguments.mapM freshenTermWitnessSites)
  | .bytes operation arguments => return .bytes operation (← arguments.mapM freshenTermWitnessSites)
  | .bytesAt value index => return .bytesAt (← freshenTermWitnessSites value) index
  | .call name arguments => return .call name (← arguments.mapM freshenTermWitnessSites)
  | .composite type leaves => return .composite type (← leaves.mapM freshenTermWitnessSites)
  | .project value projection => return .project (← freshenTermWitnessSites value) projection
  | .index value index => return .index (← freshenTermWitnessSites value) (← freshenTermWitnessSites index)
  | .effect kind label result => return .effect kind label (← freshenTermWitnessSites result)
  | .at span value => return .at span (← freshenTermWitnessSites value)
  | value => pure value

mutual
private partial def freshenStatementWitnessSites (statement : Statement) : ExpansionM Statement := do
  match statement with
  | .bind name type value => return .bind name type (← freshenTermWitnessSites value)
  | .evaluate value => return .evaluate (← freshenTermWitnessSites value)
  | .assert condition message => return .assert (← freshenTermWitnessSites condition) message
  | .return value => return .return (← value.mapM freshenTermWitnessSites)
  | .branch condition yes no =>
    return .branch (← freshenTermWitnessSites condition)
      (← freshenStatementsWitnessSites yes) (← freshenStatementsWitnessSites no)
  | .forRange index start stop body =>
    return .forRange index start stop (← freshenStatementsWitnessSites body)
  | .stage capability key type value =>
    return .stage capability key type (← freshenTermWitnessSites value)
  | .readCell .. => pure statement
  | .readMap state destination keyType valueType key =>
    return .readMap state destination keyType valueType (← freshenTermWitnessSites key)
  | .readMember state destination keyType valueType key =>
    return .readMember state destination keyType valueType (← freshenTermWitnessSites key)
  | .writeCell state type value => return .writeCell state type (← freshenTermWitnessSites value)
  | .writeMap state keyType valueType key value =>
    return .writeMap state keyType valueType (← freshenTermWitnessSites key)
      (← freshenTermWitnessSites value)
  | .emitEvent kind payload => return .emitEvent kind (← freshenTermWitnessSites payload)
  | .claimContractCall address entryPointHash commitment =>
    return .claimContractCall (← freshenTermWitnessSites address)
      (← freshenTermWitnessSites entryPointHash) (← freshenTermWitnessSites commitment)
  | .claimShielded kind digest => return .claimShielded kind (← freshenTermWitnessSites digest)

private partial def freshenStatementsWitnessSites (body : List Statement) : ExpansionM (List Statement) :=
  body.mapM freshenStatementWitnessSites
end

namespace Internal

mutual
private partial def expandRangeStatement (program : Program) (statement : Statement) : ExpansionM (List Statement) := do
  match statement with
  | .branch condition yes no =>
    return [.branch condition (← expandRangeBody program yes) (← expandRangeBody program no)]
  | .forRange index start stop body => do
    if flatStaticAssertionSequence body then
      return [.forRange index start stop body]
    if let some name := flatUnitWitnessCallName program index body then
      let mut reversed := []
      for value in [start:stop] do
        let site ← freshLoopWitnessSite
        reversed := .evaluate (.witnessCall site name [.native value]) :: reversed
      return reversed.reverse
    if let some (alias, name, argument, witnessValue, condition, message) :=
        flatFieldWitnessAssertion program index body then
      let mut reversed := []
      for value in [start:stop] do
        let indexLiteral := .native value
        let site ← freshLoopWitnessSite
        let witnessArgument := replaceFlatLoopIndex index indexLiteral argument
        let call := preserveFlatCallSpans witnessValue
          (.witnessCall site name [witnessArgument])
        let some condition := replaceFlatWitnessAssertion alias index call indexLiteral condition
          | panic! "checked flat witness assertion changed shape during expansion"
        reversed := .assert condition message :: reversed
      return reversed.reverse
    let mut reversed := []
    for value in [start:stop] do
      let body ← expandRangeBody program body
      let body ← freshenStatementsWitnessSites body
      let indexValue := Statement.bind index (.scalar .native) (.native value)
      reversed := .branch (.bool true) (indexValue :: body) [] :: reversed
    return reversed.reverse
  | statement => return [statement]

partial def expandRangeBody (program : Program) (body : List Statement) : ExpansionM (List Statement) := do
  let mut expanded := []
  for statement in body do
    expanded := expanded ++ (← expandRangeStatement program statement)
  pure expanded
end

end Internal

end Noctium.Helpers
