import Noctium.Frontend.Core.CoinState
import Noctium.Frontend.Core.NominalPositions

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

private def bindLedgerLocal (state : EntryEffects) (parent : Option (TSyntax `term))
    (id : Ident) (source : TSyntax `nlexpr) : CommandElabM EntryEffects := do
  ensureFresh state.env id
  let name := id.getId.toString
  let interface ← checkedContractRef state.contractRefBindings (readTree source)
  let scope := state.scope.towards source {type := .bool}
  let scope := if scope.mode matches .field then scope else {scope with mode := .uint}
  let {type := ty, term := value, nominal, trace} := (← walk scope (readTree source)).top
  let ordinal := match nominal with
    | some (.uint type) => some type
    | _ => none
  let field := match nominal with
    | some (.field type) => some type
    | _ => none
  let bound := {state with
    env := (name, ty, value) :: state.env
    nominalUIntBindings := bindCircuitNominal state.nominalUIntBindings name ordinal
    nominalFieldBindings := (name, field) :: state.nominalFieldBindings
    traces := (name, trace.leaf) :: state.traces
    contractRefBindings := bindContractRef state.contractRefBindings name interface}
  if alwaysEvaluates value then return bound
  if state.constructing then
    throwErrorAt source "a constructor local requires a total expression"
  let guard ← match parent with
    | none => `(none)
    | some condition => `(some $condition)
  return bound.pushEffect (← spanTerm source) guard (← evaluated value name)

private def ledgerLoop? (state : EntryEffects) (statement : TSyntax `nlstatement) :
    CommandElabM (Option (Ident × Array (Nat ⊕ String) × Array (TSyntax `nlstatement))) := do
  let limit := ({} : Helpers.Limits).maxSourceNodes
  match statement with
  | `(nlstatement| for $id:ident in $lo:num ..< $hi:num do $body:nlstatement* end) =>
    if lo.getNat > hi.getNat then throwErrorAt statement "finite range start exceeds its stop"
    if hi.getNat ≥ 2 ^ 248 then throwErrorAt hi "finite range endpoint exceeds 248 bits"
    let count := hi.getNat - lo.getNat
    if state.iterations + count > limit then throwErrorAt statement "ledger iteration budget exceeded"
    let values := (Array.range count).map fun i => Sum.inl (lo.getNat + i)
    return some (id, values, body)
  | `(nlstatement| for $id:ident in $xs:ident do $body:nlstatement* end) =>
    let some view := state.sequences.find? (·.name == xs.getId.toString)
      | throwErrorAt xs "expected an aggregate circuit input"
    let values := view.fields.toArray.map fun (field, _) => Sum.inr field
    return some (id, values, body)
  | _ => return none

private def bindLedgerIteration (state : EntryEffects) (id : Ident) (item : Nat ⊕ String) :
    CommandElabM EntryEffects := do
  ensureFresh state.env id
  let name := id.getId.toString
  match item with
  | .inl index =>
    let term ← `(Noctium.Expr.native $(natTerm index))
    return {state with env := (name, .native, term) :: state.env}
  | .inr field =>
    let some (_, ty, term) := state.env.find? (·.1 == field)
      | throwErrorAt id "ledger loop requires a readable input field"
    let ordinal := (state.nominalUIntBindings.lookup field).join
    let nominal := (state.nominalFieldBindings.lookup field).join
    let trace := (state.addressTraces.lookup field).getD .raw
    return {state with
      env := (name, ty, term) :: state.env
      nominalUIntBindings := bindCircuitNominal state.nominalUIntBindings name ordinal
      nominalFieldBindings := (name, nominal) :: state.nominalFieldBindings
      contractRefBindings := bindContractRef state.contractRefBindings name (state.contractRefBindings.lookup field)
      traces := (name, trace) :: state.traces}

private def elaborateCall (state : EntryEffects) (parent : Option (TSyntax `term))
    (statement : TSyntax `nlstatement) (destination : Option Ident) (path : Ident)
    (supplied : CallArguments) : CommandElabM EntryEffects := do
  if state.constructing then throwErrorAt statement "contract calls are forbidden in constructors"
  if state.rawClaim then throwErrorAt statement "cannot mix raw claims and typed calls"
  let .str (.str .anonymous target) operation := path.getId
    | throwErrorAt path "expected a typed target and method"
  let some interfaceName := state.contractRefBindings.lookup target
    | throwErrorAt path "call requires a typed contract reference"
  let some method := (← interfaceMethods interfaceName).find? (·.operation == operation)
    | throwErrorAt path s!"contract interface '{interfaceName}' has no entry '{operation}'"
  let sources ← callArgumentSources method supplied statement
  let group := method.singleGroup?
  unless group.isSome || (method.resultViews.isEmpty && method.resultFields.length ≤ 1) do
    throwErrorAt statement "call requires one flat group of scalar or opaque fields, one scalar or unit. Use callCommitment for other layouts"
  unless method.argumentNominalFields.isEmpty && method.resultNominalFields.isEmpty do
    throwErrorAt statement "call does not support nominal Field values"
  let span ← spanTerm statement
  let guard ← match parent with
    | none => `(none)
    | some condition => `(some $condition)
  let address ← checkedExpression state.env (← `(nlexpr| $(mkIdent (.mkSimple target)):ident)) (.bytes 32)
  let mut arguments := #[]
  for ((name, ty), source) in method.argumentFields.zip sources do
    let value ← namingArgument method name <| checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings
      source {type := ty, contractRef := method.argumentContractRefs.lookup name, nominalUInt := method.argumentNominalUInts.lookup name} state.nominalFieldBindings
    arguments := arguments.push (← `({name := $(stringTerm name), ty := $(← tyTerm ty), value := $value, span := $span : Noctium.Output}))
  let (opening, next) := chooseBranchLocalName state.env state.usedLocalNames state.nextLocal "noctium_opening_"
  let mut bound := {state with nextLocal := next, usedLocalNames := opening :: state.usedLocalNames}
  let mut results := #[]
  let mut wires := #[]
  if method.resultFields.isEmpty && destination.isSome then
    throwErrorAt statement s!"'{operation}' returns unit. Write 'call {path.getId}(arguments)' without let"
  if let some id := destination then
    ensureFresh state.env id
  for (name, ty) in method.resultFields do
    let some id := destination
      | throwErrorAt statement s!"bind the result with 'let receipt := call {path.getId}(arguments)'"
    let localName := if group.isSome then s!"{id.getId}.{name}" else id.getId.toString
    if group.isSome then ensureFresh bound.env (mkIdentFrom id (.mkSimple localName))
    let (wire, next) := chooseBranchLocalName bound.env bound.usedLocalNames bound.nextLocal "noctium_result_"
    results := results.push (← `(($(stringTerm name), $(← tyTerm ty))))
    wires := wires.push (stringTerm wire)
    let env ← addReferenceAs bound.env localName wire ty
    let answers := if mentionsValue state.callerValues address then
        env.filterMap fun (name, _, value) => if name == localName then some value else none
      else []
    bound := {bound with
      env
      callerValues := answers ++ bound.callerValues
      nextLocal := next
      usedLocalNames := wire :: bound.usedLocalNames
      contractRefBindings := bindContractRef bound.contractRefBindings localName (method.resultContractRefs.lookup name)
      nominalUIntBindings := bindCircuitNominal bound.nominalUIntBindings localName (method.resultNominalUInts.lookup name)}
  let resultNominals ← method.resultNominalUInts.toArray.mapM fun (field, nominal) =>
    `(($(stringTerm field), $(stringTerm nominal.name)))
  let groupTerm := fun (group : Option String) => match group with
    | some name => `(some $(stringTerm name))
    | none => `(none)
  let resultGroup ← groupTerm group
  let argumentGroup ← groupTerm method.argumentGroup?
  let site ← `({
    span := $span, index := $(natTerm state.terms.size), guard := $guard,
    target := $address, interfaceName := $(stringTerm interfaceName.toString),
    method := $(stringTerm operation), arguments := [$arguments,*], results := [$results,*],
    resultGroup := $resultGroup, resultNominals := [$resultNominals,*],
    argumentGroup := $argumentGroup,
    opening := $(stringTerm opening), wires := [$wires,*] : Noctium.CallContinuation})
  return {(bound.pushEffect span guard (← `(Noctium.CallContinuation.claim $site))) with sites := state.sites.push site}

namespace Frontend.Core.Internal

partial def elaborateStatements (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat)
    (statements : Array (TSyntax `nlstatement)) (initial : EntryEffects)
    (functions : List LedgerFunction) :
    CommandElabM EntryEffects := do
  let mut state := initial
  for statement in statements do
    if let some (id, values, body) ← ledgerLoop? state statement then
      let empty := values.isEmpty
      let values := if empty then #[Sum.inl 0] else values
      for value in values do
        if state.iterations ≥ ({} : Helpers.Limits).maxSourceNodes then
          throwErrorAt statement "ledger iteration budget exceeded"
        let scope ← bindLedgerIteration state id value
        let after ← elaborateStatements schema parent (depth + 1) body
          {scope with iterations := scope.iterations + 1} functions
        unless after.coins.map Prod.fst == state.coins.map Prod.fst do
          throwErrorAt statement "a ledger loop cannot introduce a coin binding"
        if empty then state := {state with iterations := after.iterations}
        else
          state := {after with
            env := state.env
            nominalUIntBindings := state.nominalUIntBindings
            nominalFieldBindings := state.nominalFieldBindings
            contractRefBindings := state.contractRefBindings
            traces := state.traces
            optionalRecordHeads := state.optionalRecordHeads}
      continue
    match statement with
    | `(nlstatement| let $id:ident := call $path:ident($args:nlexpr,*)) =>
      state ← elaborateCall state parent statement (some id) path (.ordered args.getElems)
    | `(nlstatement| let $id:ident := call $path:ident({$fields:noctium_record_field,*})) =>
      state ← elaborateCall state parent statement (some id) path (.record fields.getElems)
    | `(nlstatement| $word:ident $path:ident ($args:nlexpr,*)) =>
      unless word.getId == `call do throwErrorAt word "expected call"
      state ← elaborateCall state parent statement none path (.ordered args.getElems)
    | `(nlstatement| $word:ident $path:ident ({$fields:noctium_record_field,*})) =>
      unless word.getId == `call do throwErrorAt word "expected call"
      state ← elaborateCall state parent statement none path (.record fields.getElems)
    | `(nlstatement| let $id:ident := $value:nlexpr) =>
      state ← bindLedgerLocal state parent id value
      state := {state with diagnostics := state.diagnostics ++ (← sourceAssertions value.raw).toArray}
    | `(nlstatement| $id:ident($args:ident,*)) =>
      let some fn := functions.find? (·.name == id.getId)
        | throwErrorAt id "unknown ledger function"
      unless args.getElems.size == fn.parameters.length do
        throwErrorAt id "ledger function argument count mismatch"
      let mut bindings := []
      let mut traces := []
      for ((param, ty), arg) in fn.parameters.zip args.getElems.toList do
        let value ← checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings
          (← withRef arg `(nlexpr| $arg:ident)) ty state.nominalFieldBindings
        bindings := (param, ty.type, value) :: bindings
        traces := (param, (state.addressTraces.lookup arg.getId.toString).getD .raw) :: traces
      let after ← elaborateStatements schema parent (depth + 1) fn.body {state with
        env := bindings
        sequences := []
        nominalUIntBindings := fn.parameters.map fun (n, ty) => (n, ty.nominalUInt)
        nominalFieldBindings := fn.parameters.map fun (n, ty) => (n, ty.nominalField)
        contractRefBindings := []
        traces
        optionalRecordHeads := []} []
      state := {after with
        env := state.env
        sequences := state.sequences
        nominalUIntBindings := state.nominalUIntBindings
        nominalFieldBindings := state.nominalFieldBindings
        contractRefBindings := state.contractRefBindings
        traces := state.traces
        optionalRecordHeads := state.optionalRecordHeads}
    | `(nlstatement| $effect:nleffect) =>
      if mentionsNominal state.nominalFieldBindings none effect.raw &&
          !hasOnlyCheckedNominalFieldPosition schema state effect then
        throwErrorAt effect "nominal Field effects require a direct scalar Cell write"
      let before := state.terms.size
      state ← elaborateEntryEffect schema parent depth state effect
      if startsWith "when" effect then
        for index in [before:state.terms.size] do
          state := {state with whenSites := state.whenSites.push (index, parent.isSome)}
      if state.constructing then
        unless state.terms.size == before + 1 do throwErrorAt effect "unsupported constructor operation"
        if let `(nleffect| assert $_:nlexpr, $msg:str) := effect then
          state := {state with constructorRules := state.constructorRules.push (← ruleSite before effect.raw msg)}
        let action ← constructorStatementAction effect state.terms.back! state.guards.back!
        state := {state with terms := state.terms.pop.push action}
      state := {state with diagnostics := state.diagnostics ++ (← sourceAssertions effect.raw).toArray}
    | `(nlstatement| if $condition:nlexpr then { $thenStatements:nlstatement* }
        else { $elseStatements:nlstatement* }) => do
      state := {state with diagnostics := state.diagnostics ++ (← sourceAssertions condition.raw).toArray}
      let present? := match (readTree condition).form with
        | .control (.name id) => some id.getId.toString
        | _ => none
      let condition ← checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings condition
        {type := .bool} state.nominalFieldBindings
      let parentExpression ← match parent with
        | some expression => pure expression
        | none => `(Noctium.Expr.bool Bool.true)
      let thenPath : Option (TSyntax `term) := some (←
        `(Noctium.GuardedExpression.activityGuardWithin
          $parentExpression $condition))
      let negated ← `(Noctium.Expr.eq $condition (Noctium.Expr.bool Bool.false))
      let elsePath : Option (TSyntax `term) := some (←
        `(Noctium.GuardedExpression.activityGuardWithin
          $parentExpression $negated))
      let before := state.terms.size
      let branchEnv := state.env
      let branchNominalUIntBindings := state.nominalUIntBindings
      let branchNominalFieldBindings := state.nominalFieldBindings
      let branchContractRefs := state.contractRefBindings
      let branchTraces := state.traces
      let branchOptionalRecordHeads := state.optionalRecordHeads
      let branchCoins := state.coins
      let branchPresent := state.presentCoins
      let branchUnused := state.unusedCoins
      let checkArm := fun (after : EntryEffects) => unusedCoinError
        (after.unusedCoins.filter fun name => (branchCoins.lookup name.getId.toString).isNone)
      let afterThen ← elaborateStatements schema thenPath (depth + 1) thenStatements
        {state with presentCoins := present?.toList ++ branchPresent} functions
      checkArm afterThen
      let notHere := branchUnused.filter fun name =>
        ((branchCoins.lookup name.getId.toString).bind (·.condition)).isSome &&
          ((branchCoins.lookup name.getId.toString).bind (·.condition)) == present?
      let afterElse ← elaborateStatements schema elsePath (depth + 1) elseStatements
        {afterThen with
          coins := branchCoins
          presentCoins := branchPresent
          unusedCoins := branchUnused.filter fun name => !notHere.any (·.getId == name.getId)
          env := branchEnv
          nominalUIntBindings := branchNominalUIntBindings
          nominalFieldBindings := branchNominalFieldBindings
          contractRefBindings := branchContractRefs
          traces := branchTraces
          optionalRecordHeads := branchOptionalRecordHeads} functions
      checkArm afterElse
      let joinedCoins := branchCoins.map fun (name, coin) =>
        let arms := [afterThen, afterElse].filterMap (·.coins.lookup name)
        (name, {coin with
          beforeCheckpoint := arms.any (·.beforeCheckpoint)
          discarded := arms.any (·.discarded)})
      state := {afterElse with
        coins := joinedCoins
        presentCoins := branchPresent
        unusedCoins := branchUnused.filter fun name =>
          (afterThen.unusedCoins ++ afterElse.unusedCoins).any (·.getId == name.getId)
        env := branchEnv
        nominalUIntBindings := branchNominalUIntBindings
        nominalFieldBindings := branchNominalFieldBindings
        contractRefBindings := branchContractRefs
        traces := branchTraces
        optionalRecordHeads := branchOptionalRecordHeads}
      if state.terms.size == before && !alwaysEvaluates condition then
        let guard ← match parent with
          | none => `(none)
          | some expression => `(some $expression)
        let check ← evaluated condition
        let check ← if state.constructing then constructorStatementAction statement check guard
          else pure check
        state := state.pushEffect (← spanTerm statement) guard check
    | _ => throwErrorAt statement "unsupported Noctium state statement"
  pure state

end Frontend.Core.Internal

end Noctium
