import Noctium.Authoring.Expression.ControlCall

namespace Noctium.Authoring.Internal
open Lean Elab Command Surface
open Noctium.Helpers

private abbrev Source := TSyntax `nlexpr
private abbrev Steps := List (CallbackStep Source)

def stepParts : CallbackStep Source → Option Ident × Source
  | .bind _ name value => (some name, value)
  | .require _ condition _ => (none, condition)

def conditionalArms? (source : Source) : Option (Source × Source) :=
  match source with
  | `(nlexpr| ite($_condition, $yes, $no))
  | `(nlexpr| if $_condition then $yes else $no) => some (yes, no)
  | _ => none

def expressionReturnsAlias (aliases : List String) (source : Source) : _root_.Bool :=
  (resultReferenceNames source).any aliases.contains

def aliasAfterBinding (aliases : List String) (binder : String) (source : Source) : List String :=
  let others := aliases.filter (· != binder)
  if expressionReturnsAlias aliases source then binder :: others else others

private def aliasesBelow (aliases : List String) (parameters : List Ident) : List String :=
  aliases.filter fun name => !parameters.any (·.getId.toString == name)

def callbackExpectedSourceIndices (steps : Steps) (result : Source) : List Nat := Id.run do
  let mut pending := resultReferenceNames result
  let mut selected : List Nat := []
  for (step, index) in steps.zipIdx.reverse do
    let .bind _ binder source := step | continue
    let name := binder.getId.toString
    if pending.contains name then
      selected := index :: selected
      pending := ((pending.filter (· != name)) ++ resultReferenceNames source).eraseDups
  return selected.eraseDups

def callbackResultReferenceNames (steps : Steps) (source : Source) : List String := Id.run do
  let mut pending := resultReferenceNames source
  for step in steps.reverse do
    let .bind _ binder value := step | continue
    let name := binder.getId.toString
    if pending.contains name then
      pending := ((pending.filter (· != name)) ++ resultReferenceNames value).eraseDups
  return pending

partial def containsIdentifierName (names : List String) (source : Syntax) : _root_.Bool :=
  (source.isIdent && names.contains source.getId.toString) ||
    source.getArgs.any (containsIdentifierName names)

partial def needsExpectedResult (source : Source) : _root_.Bool :=
  if (conditionalArms? source).isSome then Bool.true
  else match readControl source with
    | some (.map ..) => Bool.true
    | some (.binding name value body) =>
      if expressionReturnsAlias [name.getId.toString] body then needsExpectedResult value
      else needsExpectedResult body
    | some (.block steps result) =>
      needsExpectedResult result ||
        (callbackExpectedSourceIndices steps result).any fun index =>
          match steps[index]? with
          | some (.bind _ _ value) => needsExpectedResult value
          | _ => Bool.false
    | _ => Bool.false

private def isVector : ResultType → _root_.Bool
  | .composite (.vector ..) => Bool.true
  | _ => Bool.false

private def directWitnessArguments (aliases : List String) (function : Ident)
    (arguments : List Source) : CommandElabM (List ResultType) := do
  let direct := arguments.zipIdx.filterMap fun (argument, index) =>
    if expressionReturnsAlias aliases argument then some index else none
  if direct.isEmpty then return []
  let signature ← witnessSignature function
  pure <| direct.filterMap fun index => do
    let parameter ← signature.parameters[index]?
    guard (isVector parameter.type)
    pure parameter.type

partial def expectedVectorWitnessArguments (aliases : List String) (source : Source) :
    CommandElabM (List ResultType) := do
  if aliases.isEmpty then return []
  match readControl source with
  | some (.witness function arguments) =>
    let direct ← directWitnessArguments aliases function arguments
    pure (direct ++ (← arguments.flatMapM (expectedVectorWitnessArguments aliases)))
  | some (.binding name value body) =>
    let inner := aliasAfterBinding aliases name.getId.toString value
    pure ((← expectedVectorWitnessArguments aliases value) ++
      (← expectedVectorWitnessArguments inner body))
  | some (.block steps result) =>
    let mut found := []
    let mut inner := aliases
    for step in steps do
      let (binder, value) := stepParts step
      found := found ++ (← expectedVectorWitnessArguments inner value)
      if let some binder := binder then
        inner := aliasAfterBinding inner binder.getId.toString value
    pure (found ++ (← expectedVectorWitnessArguments inner result))
  | some (.map sequences parameters body) =>
    pure ((← sequences.flatMapM (expectedVectorWitnessArguments aliases)) ++
      (← expectedVectorWitnessArguments (aliasesBelow aliases parameters) body))
  | some (.fold initial sequences parameters body) =>
    pure ((← (initial :: sequences).flatMapM (expectedVectorWitnessArguments aliases)) ++
      (← expectedVectorWitnessArguments (aliasesBelow aliases parameters) body))
  | _ => source.raw.getArgs.toList.flatMapM fun child =>
      expectedVectorWitnessArguments aliases ⟨child⟩

partial def hasShapeEqualityUse (aliases : List String) (source : Source) : _root_.Bool :=
  if aliases.isEmpty then Bool.false
  else if comparesAlias source then Bool.true
  else match readControl source with
    | some (.binding name value body) =>
      hasShapeEqualityUse aliases value ||
        hasShapeEqualityUse (aliasAfterBinding aliases name.getId.toString value) body
    | some (.block steps result) => Id.run do
      let mut inner := aliases
      for step in steps do
        let (binder, value) := stepParts step
        if hasShapeEqualityUse inner value then return Bool.true
        if let some binder := binder then
          inner := aliasAfterBinding inner binder.getId.toString value
      return hasShapeEqualityUse inner result
    | some (.map sequences parameters body) =>
      sequences.any (hasShapeEqualityUse aliases) ||
        hasShapeEqualityUse (aliasesBelow aliases parameters) body
    | some (.fold initial sequences parameters body) =>
      (initial :: sequences).any (hasShapeEqualityUse aliases) ||
        hasShapeEqualityUse (aliasesBelow aliases parameters) body
    | _ => source.raw.getArgs.any fun child => hasShapeEqualityUse aliases ⟨child⟩
where
  comparesAlias (source : Source) : _root_.Bool :=
    match source with
    | `(nlexpr| eq($left, $right)) =>
      expressionReturnsAlias aliases left || expressionReturnsAlias aliases right
    | _ => Bool.false

end Noctium.Authoring.Internal
