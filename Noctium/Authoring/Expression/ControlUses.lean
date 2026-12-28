import Noctium.Authoring.Expression.ControlCall

namespace Noctium.Authoring.Internal
open Lean Elab Command Surface
open Noctium.Helpers

private abbrev Source := Surface.Tree
private abbrev Steps := List (CallbackStep Source)

def conditionalArms? (source : Source) : Option (Source × Source) :=
  match source.form with
  | .number (.conditional _ _ yes no) => some (yes, no)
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

def containsIdentifierName (names : List String) (source : Syntax) : _root_.Bool :=
  match source with
  | .ident _ _ name _ => names.contains name.toString
  | .node _ _ children =>
    children.attach.any fun ⟨child, _⟩ => containsIdentifierName names child
  | _ => Bool.false
termination_by sizeOf source
decreasing_by
  rename_i inside
  have := Array.sizeOf_lt_of_mem inside
  simp +arith
  omega

partial def needsExpectedResult (source : Source) : _root_.Bool :=
  match source.form with
  | .number (.conditional ..) | .control (.map ..) => Bool.true
  | .control (.binding name value body) =>
    if expressionReturnsAlias [name.getId.toString] body then needsExpectedResult value
    else needsExpectedResult body
  | .control (.block steps result) =>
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
  match source.form with
  | .control (.witness function arguments) =>
    let direct ← directWitnessArguments aliases function arguments
    pure (direct ++ (← arguments.flatMapM (expectedVectorWitnessArguments aliases)))
  | .control (.binding name value body) =>
    let inner := aliasAfterBinding aliases name.getId.toString value
    pure ((← expectedVectorWitnessArguments aliases value) ++
      (← expectedVectorWitnessArguments inner body))
  | .control (.block steps result) =>
    let mut found := []
    let mut inner := aliases
    for step in steps do
      let (binder, value) := step.parts
      found := found ++ (← expectedVectorWitnessArguments inner value)
      if let some binder := binder then
        inner := aliasAfterBinding inner binder.getId.toString value
    pure (found ++ (← expectedVectorWitnessArguments inner result))
  | .control (.map sequences parameters body) =>
    pure ((← sequences.flatMapM (expectedVectorWitnessArguments aliases)) ++
      (← expectedVectorWitnessArguments (aliasesBelow aliases parameters) body))
  | .control (.fold initial sequences parameters body) =>
    pure ((← (initial :: sequences).flatMapM (expectedVectorWitnessArguments aliases)) ++
      (← expectedVectorWitnessArguments (aliasesBelow aliases parameters) body))
  | _ => source.children.flatMapM (expectedVectorWitnessArguments aliases)

partial def hasShapeEqualityUse (aliases : List String) (source : Source) : _root_.Bool :=
  if aliases.isEmpty then Bool.false
  else match source.form with
    | .number (.equal left right) =>
      expressionReturnsAlias aliases left || expressionReturnsAlias aliases right ||
        hasShapeEqualityUse aliases left || hasShapeEqualityUse aliases right
    | .control (.binding name value body) =>
      hasShapeEqualityUse aliases value ||
        hasShapeEqualityUse (aliasAfterBinding aliases name.getId.toString value) body
    | .control (.block steps result) => Id.run do
      let mut inner := aliases
      for step in steps do
        let (binder, value) := step.parts
        if hasShapeEqualityUse inner value then return Bool.true
        if let some binder := binder then
          inner := aliasAfterBinding inner binder.getId.toString value
      return hasShapeEqualityUse inner result
    | .control (.map sequences parameters body) =>
      sequences.any (hasShapeEqualityUse aliases) ||
        hasShapeEqualityUse (aliasesBelow aliases parameters) body
    | .control (.fold initial sequences parameters body) =>
      (initial :: sequences).any (hasShapeEqualityUse aliases) ||
        hasShapeEqualityUse (aliasesBelow aliases parameters) body
    | _ => source.children.any (hasShapeEqualityUse aliases)

end Noctium.Authoring.Internal
