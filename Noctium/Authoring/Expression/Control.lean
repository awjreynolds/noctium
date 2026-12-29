import Noctium.Authoring.Expression.ControlIteration
import Noctium.Authoring.Expression.ControlUses

namespace Noctium.Authoring.Internal
open Lean Elab Command Surface
open Noctium.Helpers

private abbrev Source := Surface.Tree

private def lowerName (context : LowerContext) (expected : Option ResultType)
    (allowShapeOnly : _root_.Bool) (name : Ident) : ExprM Lowered := do
  let some (_, type, term, (nominalUInt, nominalField), nominalUIntFields) :=
      context.env.find? (·.1 == name.getId.toString)
    | throwErrorAt name s!"unknown readable witness value '{name.getId}'"
  let found : Lowered := {type, term, nominalUInt, nominalField, nominalUIntFields}
  let .ref reference := term | return found
  let state ← get
  if state.shapeOnlyRefs.contains reference then
    unless allowShapeOnly && expected.isNone do
      throwErrorAt name "empty map has no element type. Use a typed result context at its definition"
    return {type, term, shapeOnly := Bool.true}
  let some parameter := state.iterationParameters.find? (·.reference == reference) | return found
  match parameter.views with
  | [(view, type)] => pure {type, term := .ref view}
  | [] => throwErrorAt name (unresolvedIterationDiagnostic parameter.surfaceName)
  | _ => throwErrorAt name
      s!"empty tuple item '{parameter.surfaceName}' has multiple inferred types. Use a typed binding"

private def freshLet (name : Ident) : ExprM String := do
  let ordinal := (← get).nextLet
  modify fun state => {state with nextLet := ordinal + 1}
  pure s!"__noctium_let_{ordinal}_{name.getId}"

private def bind (env : SurfaceEnv) (name : Ident) (reference : String) (value : Lowered) :
    SurfaceEnv :=
  (name.getId.toString, value.type, .ref reference, (value.nominalUInt, value.nominalField),
    value.nominalUIntFields) :: env

private def after (before : List Lowered) (statements : List Statement) (result : Lowered) :
    Lowered :=
  let {signatures, witnessNames, generatedValidity, ..} :=
    mergeLowered result.type result.term (before ++ [result])
  {result with before := statements ++ result.before, signatures, witnessNames, generatedValidity}

private def lowerLet (scope : LowerScope) (context : LowerContext) (expected : Option ResultType)
    (allowShapeOnly : _root_.Bool) (name : Ident) (source body : Source) : ExprM Lowered := do
  let key := name.getId.toString
  let returned := expressionReturnsAlias [key] body
  let argumentTypes ← if needsExpectedResult source then
      liftM (expectedVectorWitnessArguments [key] body)
    else pure []
  let sourceExpected := if expected.isSome && returned then expected else
    match argumentTypes.eraseDups with
    | [type] => some type
    | _ => none
  let compared := sourceExpected.isNone &&
    (needsExpectedResult source || !(← get).shapeOnlyRefs.isEmpty) &&
    hasShapeEqualityUse [key] body
  let value ← context.lower source sourceExpected (compared || (allowShapeOnly && returned))
  let reference ← freshLet name
  if value.shapeOnly then
    modify fun state => {state with shapeOnlyRefs := reference :: state.shapeOnlyRefs}
  let inner := scope context.callPrefix (bind context.env name reference value)
  let body ← inner.lower body expected allowShapeOnly
  if value.shapeOnly then
    modify fun state => {state with shapeOnlyRefs := state.shapeOnlyRefs.filter (· != reference)}
  pure (after [value] (value.before ++ [.bind reference value.type value.term]) body)

private def siblingSourceTypes (context : LowerContext) (steps : List (CallbackStep Source))
    (result : Source) : ExprM (List (Nat × ResultType)) := do
  let state ← get
  let some (yes, no) := conditionalArms? result | return []
  let unresolved := fun arm => hasUnresolvedIterationReferenceNames context.env state
    (callbackResultReferenceNames steps arm)
  let (arm, sibling) ← match unresolved yes, unresolved no with
    | .true, .false => pure (yes, no)
    | .false, .true => pure (no, yes)
    | _, _ => return []
  let bound := steps.filterMap fun step => step.parts.1.map (·.getId.toString)
  let inScope := !containsIdentifierName bound sibling &&
    (resultReferenceNames sibling).all fun name => context.env.any (·.1 == name)
  unless inScope do return []
  let some type ← probeIterationResultType (context.lower sibling none Bool.false) state
    | return []
  pure ((callbackExpectedSourceIndices steps arm).map (·, type))

private def lowerRequired (context : LowerContext) (condition : Source) : ExprM Lowered := do
  let allowAssertThen := (← get).allowAssertThen
  modify fun state => {state with allowAssertThen := Bool.true}
  let value ← context.lower condition none Bool.false
  modify fun state => {state with allowAssertThen}
  coerce condition value .bool

private def lowerBlock (scope : LowerScope) (context : LowerContext)
    (expected : Option ResultType) (steps : List (CallbackStep Source)) (result : Source) :
    ExprM Lowered := do
  let returned := if expected.isSome then callbackExpectedSourceIndices steps result else []
  let siblings ← if expected.isNone && !(← get).iterationParameters.isEmpty then
      siblingSourceTypes context steps result
    else pure []
  let mut inner := context
  let mut lowered := []
  for (step, index) in steps.zipIdx do
    match step with
    | .bind site name source =>
      let span ← liftM (spanValue site)
      let sourceExpected := if returned.contains index then expected else siblings.lookup index
      let value ← inner.lower source sourceExpected Bool.false
      let reference ← freshLet name
      inner := scope context.callPrefix (bind inner.env name reference value)
      let statement := Statement.bind reference value.type (.at span value.term)
      lowered := {value with before := value.before ++ [statement]} :: lowered
    | .require site condition message =>
      let span ← liftM (spanValue site)
      let value ← lowerRequired inner condition
      let statement := Statement.assert (.at span value.term) (some message.getString)
      lowered := {value with before := value.before ++ [statement]} :: lowered
  let result ← inner.lower result expected Bool.false
  pure (mergeLowered result.type result.term (lowered.reverse ++ [result]))

private def lowerAssertion (context : LowerContext) (site condition : Source)
    (message : TSyntax `str) : ExprM Lowered := do
  let condition ← coerce site (← context.lower condition none Bool.false) .bool
  let statement := Statement.assert (.at (← spanValue site) condition.term) (some message.getString)
  pure {mergeLowered .unit .unit [condition] with before := condition.before ++ [statement]}

def lowerControl (scope : LowerScope) (context : LowerContext) (expected : Option ResultType)
    (allowShapeOnly : _root_.Bool) (site : Source) : Control Source → ExprM Lowered
  | .name name => lowerName context expected allowShapeOnly name
  | .binding name value body => lowerLet scope context expected allowShapeOnly name value body
  | .block steps result => lowerBlock scope context expected steps result
  | .map sequences parameters body =>
    lowerMap scope context expected allowShapeOnly site sequences parameters body
  | .fold initial sequences parameters body =>
    lowerFold scope context site initial sequences parameters body
  | .assertThen condition message body => do
    unless (← get).allowAssertThen do
      throwErrorAt site "inline assertion is accepted only inside an explicit assert statement"
    let assertion ← lowerAssertion context site condition message
    let body ← context.lower body expected Bool.false
    pure (after [assertion] assertion.before body)
  | .assertUnit condition message => lowerAssertion context site condition message
  | .disclose value => do
    let value ← context.lower value none Bool.false
    pure {value with term := .disclose (← liftM (spanValue site)) value.term}
  | .call function arguments => lowerCall context site function arguments
  | .witness function arguments => lowerWitness context site function arguments
  | .copyValue _ | .assumeFreshOpening _ | .tupleAt .. | .commitment _ | .publicAddress .. =>
    throwErrorAt site "unsupported readable witness expression"

end Noctium.Authoring.Internal
