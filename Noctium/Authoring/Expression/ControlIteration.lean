import Noctium.Authoring.Expression.Shared

namespace Noctium.Authoring.Internal
open Lean Elab Command
open Noctium.Helpers

private abbrev Source := Surface.Tree

def unresolvedIterationParameter (surfaceName : String) : ExprM String := do
  let reference ← freshIterationRef "iteration-parameter"
  modify fun state => {state with
    iterationParameters := state.iterationParameters ++
      [{reference, surfaceName, views := []}]}
  pure reference

def iterationViewBindings (parameters : List IterationParameter)
    (refs : List String) : List Statement :=
  (parameters.filter fun parameter => refs.contains parameter.reference).flatMap fun parameter =>
    parameter.views.map fun (viewName, viewType) =>
      .bind viewName viewType (.ref parameter.reference)

def retainIterationScope (parameters : List IterationParameter) (refs : List String) :
    List IterationParameter :=
  parameters.filter fun parameter => !refs.contains parameter.reference

private structure CallbackParameter where
  surfaceName : String
  reference : String
  type : Option ResultType
  nominal : Option NominalUIntType
  fields : List (List String × NominalUIntType)

private structure Stage where
  span : SourceSpan
  values : List Lowered
  before : List Statement
  terms : List Helpers.Term
  staged : List (String × ResultType)
  program : Helpers.Program

private def stage (context : LowerContext) (site : Source) (values : List Lowered) :
    ExprM Stage := do
  let span ← liftM (spanValue site)
  let (before, terms, staged) ← stageIterationValues context.callPrefix context.env span values
  let program ← iterationProgram site context.programName (values.flatMap (·.signatures))
  pure {span, values, before, terms, staged, program}

private def elementTypes (context : LowerContext) (site : Source) (stage : Stage)
    (sequences : List Helpers.Term) : ExprM (List (Option ResultType)) := do
  let environment := iterationEnvironment context.env stage.staged (← get).iterationParameters
  match Iteration.sequenceElementTypesWithLimits {}
      stage.program 0 environment stage.span sequences with
  | .ok types => pure types
  | .error diagnostic => throwErrorAt site diagnostic.message

private def bindParameters (site : Source) (stage : Stage) (countMessage : String)
    (parameters : List Ident) (types : List (Option ResultType)) (folding := _root_.Bool.false) :
    ExprM (List CallbackParameter) := do
  unless parameters.length == types.length do throwErrorAt site countMessage
  let names := parameters.map (·.getId.toString)
  unless names.eraseDups.length == names.length do
    throwErrorAt site "duplicate iteration callback parameter"
  modify fun state => {state with
    iterationProgram := some stage.program
    requiresOutputViews := Bool.true}
  ((names.zip types).zip stage.values).zipIdx.mapM fun (((surfaceName, type), value), index) => do
    let reference ← if type.isSome then pure surfaceName
      else unresolvedIterationParameter surfaceName
    let (nominal, fields) ← if folding && index == 0 then
        pure (value.nominalUInt, value.nominalUIntFields)
      else liftM (iterationIdentity site value (type.getD .unit))
    pure {surfaceName, reference, type, nominal, fields}

private def callbackContext (scope : LowerScope) (context : LowerContext) (name : String)
    (parameters : List CallbackParameter) : LowerContext :=
  let bindings := parameters.map fun parameter =>
    (parameter.surfaceName, parameter.type.getD .unit,
      namedUIntTerm parameter.nominal (.ref parameter.reference), (parameter.nominal, none), parameter.fields)
  scope s!"{context.callPrefix}.{name}" (bindings ++ context.env)

private def applyCallback (context : LowerContext) (site : Source) (stage : Stage)
    (parameters : List CallbackParameter) (callback : Lowered)
    (apply : Helpers.Program → Helpers.Environment → Iteration.Operator →
      Except Noctium.Diagnostic (Helpers.Program × Helpers.Term)) : ExprM Lowered := do
  let unresolved := (parameters.filter (·.type.isNone)).map (·.reference)
  let found := (← get).iterationParameters
  let views := iterationViewBindings found unresolved
  let retained := retainIterationScope found unresolved
  modify fun state => {state with iterationParameters := retained}
  let environment := iterationEnvironment context.env stage.staged retained
  let operator := Iteration.Operator.anonymous
    (parameters.map fun parameter => {name := parameter.reference, type := none}) none
    (views ++ callback.before ++ [.return (some (callback.rawUIntTerm callback.term))])
  let values := stage.values ++ [callback]
  let program ← iterationProgram site context.programName (values.flatMap (·.signatures))
  let (program, term) ← match apply program environment operator with
    | .ok result => pure result
    | .error diagnostic => throwErrorAt site diagnostic.message
  let type ← match Helpers.inferWithLimits {} program 0 environment stage.span term with
    | .ok value => pure value.ty
    | .error diagnostic => throwErrorAt site diagnostic.message
  modify fun state => {state with
    iterationProgram := some program
    iterationWitnesses := program.witnesses
    requiresOutputViews := Bool.true}
  pure {mergeLowered type term values with before := stage.before}

private def sequenceLength (value : Lowered) : Option Nat :=
  match value.type with
  | .composite (.vector length _) | .composite (.bytes length) | .scalar (.bytes length) =>
    some length
  | .composite (.tuple elements) => some elements.length
  | _ => none

private def lowerUncalledCallback (lower : Option ResultType → ExprM Lowered) :
    ExprM (Lowered × _root_.Bool) := do
  let before ← get
  let commandState ← liftM (get : CommandElabM Command.State)
  try
    pure (← lower none, Bool.false)
  catch error =>
    unless ← liftM (isUnresolvedIterationDiagnostic before error) do throw error
    modify fun _ => before
    liftM (modifyThe Command.State (fun _ => commandState) : CommandElabM Unit)
    pure (← lower (some .unit), Bool.true)

def lowerMap (scope : LowerScope) (context : LowerContext) (expected : Option ResultType)
    (allowShapeOnly : _root_.Bool) (site : Source) (sequences : List Source)
    (parameters : List Ident) (body : Source) : ExprM Lowered := do
  if sequences.isEmpty then throwErrorAt site "map requires at least one sequence"
  let values ← sequences.mapM fun source => context.lower source none Bool.false
  let stage ← stage context site values
  let types ← elementTypes context site stage stage.terms
  let length := values.head?.bind sequenceLength
  let expectedElement := match expected with
    | some (.composite (.vector expectedLength element)) =>
      if length == some expectedLength then some (Helpers.resultTypeOfComposite element) else none
    | _ => none
  let parameters ← bindParameters site stage
    "map callback parameter count must match its sequence count" parameters types
  let lower := fun type =>
    (callbackContext scope context "map" parameters).lower body type Bool.false
  let uncalled := allowShapeOnly && expected.isNone && length == some 0 && types.any Option.isNone
  let (callback, shapeOnly) ← if uncalled then lowerUncalledCallback lower
    else pure (← lower expectedElement, Bool.false)
  let result ← applyCallback context site stage parameters callback fun program environment operator =>
    Iteration.mapWithLimits {} program 0 environment stage.span stage.terms operator
      (if shapeOnly then some .unit else expectedElement) (uintCaptures context.env)
  let nominalUIntFields := indexedNominalUIntFields (List.replicate (length.getD 0) callback)
  pure {result with shapeOnly, nominalUIntFields}

def lowerFold (scope : LowerScope) (context : LowerContext) (site initial : Source)
    (sequences : List Source) (parameters : List Ident) (body : Source) : ExprM Lowered := do
  if sequences.isEmpty then throwErrorAt site "fold requires at least one sequence"
  let initial ← context.lower initial none Bool.false
  let values ← sequences.mapM fun source => context.lower source none Bool.false
  let stage ← stage context site (initial :: values)
  let types ← elementTypes context site stage (stage.terms.drop 1)
  let parameters ← bindParameters site stage
    "fold callback needs an accumulator and one parameter per sequence" parameters
    (some initial.type :: types) Bool.true
  let callback ← (callbackContext scope context "fold" parameters).lower body none Bool.false
  requireMatchingUInt site initial.nominalUInt callback.nominalUInt
    "fold requires matching nominal UInt state"
  unless initial.nominalUIntFields == callback.nominalUIntFields do
    throwErrorAt site "fold requires matching nominal UInt fields"
  let result ← applyCallback context site stage parameters callback fun program environment operator =>
    Iteration.foldWithLimits {} program 0 environment stage.span
      (initial.rawUIntTerm stage.terms.head!) (stage.terms.drop 1) operator (uintCaptures context.env)
  pure {result with term := namedUIntTerm initial.nominalUInt result.term
                    nominalUInt := initial.nominalUInt, nominalUIntFields := initial.nominalUIntFields}

end Noctium.Authoring.Internal
