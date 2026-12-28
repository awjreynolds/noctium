import Noctium.Authoring.Expression.Shared
import Noctium.Frontend.Surface.Number

namespace Noctium.Authoring.Internal
open Lean Elab Command
open Noctium.Helpers

private abbrev Source := TSyntax `nlexpr
private abbrev Aggregate := Source × Lowered × Types.CompositeType

private def commonResultType? (left right : ResultType) : Option (ResultType × _root_.Bool) := do
  match left, right with
  | .composite source, .composite target =>
    let common ←
      if Helpers.sequenceSubtype source target then some target
      else if Helpers.sequenceSubtype target source then some source
      else none
    pure (.composite common, (source.leastUpperBound? target).isNone)
  | _, _ => pure (← Helpers.commonType left right, Bool.false)

private def equalShapes (site : Syntax) (left right : Lowered) : ExprM Lowered := do
  let isEmptySequence : ResultType → _root_.Bool
    | .composite (.vector 0 _) | .composite (.tuple []) => Bool.true
    | _ => Bool.false
  unless isEmptySequence left.type && isEmptySequence right.type do
    throwErrorAt site "shape-only empty map equality requires two zero-length sequences"
  let span ← liftM (spanValue site)
  let before := [left, right].flatMap fun value =>
    value.before ++ [.evaluate (.at span value.term)]
  pure {mergeLowered (.scalar .bool) (.bool Bool.true) [left, right] with before}

private def equalAggregates (context : LowerContext) (site : Syntax) :
    Aggregate → Aggregate → ExprM Lowered
  | (leftSource, left, leftType), (rightSource, right, rightType) => do
    let sameEnum ← compactFieldlessEnumCompatible site leftType rightType
    let common := commonResultType? left.type right.type
    unless sameEnum || common.isSome do
      let message := match leftType, rightType with
        | .enumeration _, .enumeration _ => "eq enum operands must have the same nominal type"
        | .structure _, .structure _ => "eq record operands must have the same nominal type"
        | _, _ => "eq aggregate operands must have compatible checked types"
      refuseTypes site message (leftSource, leftType) (rightSource, rightType)
    unless left.nominalUIntFields == right.nominalUIntFields do
      throwErrorAt site "eq aggregate operands must have compatible checked types"
    modify fun state => {state with requiresOutputViews := Bool.true}
    let equal := fun leftTerm rightTerm =>
      mergeLowered (.scalar .bool) (.eq leftTerm rightTerm) [left, right]
    if sameEnum then return equal (.project left.term .enumTag) (.project right.term .enumTag)
    let some (.composite target, Bool.true) := common | return equal left.term right.term
    let (before, terms) ← stageAs context.callPrefix context.env site [left, right] target
    let [leftTerm, rightTerm] := terms | throwErrorAt site "eq aggregate staging failed"
    pure {equal leftTerm rightTerm with before}

private def equalScalars (site leftSource rightSource : Source) (left right : Lowered) :
    ExprM Lowered := do
  let .scalar leftType := left.type | throwErrorAt site "eq does not accept Unit"
  let .scalar rightType := right.type | throwErrorAt site "eq does not accept Unit"
  unless left.nominalField == right.nominalField do
    throwErrorAt site "eq nominal Field operands must have the same nominal type"
  unless left.nominalUInt == right.nominalUInt do
    throwErrorAt site "eq nominal UInt operands must have the same nominal type"
  if left.nominalUInt.isSome then
    unless leftType == rightType do
      throwErrorAt site "eq nominal UInt operands do not match their declared bound"
    return mergeLowered (.scalar .bool) (.eq left.term right.term) [left, right]
  let (_, left, right) ← joinScalars site leftSource rightSource left right
  pure (mergeLowered (.scalar .bool) (.eq left.term right.term) [left, right])

def lowerEqual (context : LowerContext) (site leftSource rightSource : TSyntax `nlexpr) :
    ExprM Lowered := do
  let left ← context.lower leftSource none Bool.true
  let right ← context.lower rightSource none Bool.true
  if left.shapeOnly || right.shapeOnly then return ← equalShapes site left right
  match left.type, right.type with
  | .composite leftType, .composite rightType =>
    equalAggregates context site (leftSource, left, leftType) (rightSource, right, rightType)
  | .composite _, _ | _, .composite _ =>
    throwErrorAt site "eq aggregate operands must have compatible checked types"
  | _, _ => equalScalars site leftSource rightSource left right

def lowerSelect (context : LowerContext) (site condition yesSource noSource : TSyntax `nlexpr) :
    ExprM Lowered := do
  let condition ← context.lower condition none Bool.false
  let condition ← coerce site condition .bool
  let yes ← context.lower yesSource none Bool.false
  let no ← context.lower noSource none Bool.false
  let (.scalar _, .scalar _) := (yes.type, no.type)
    | throwErrorAt site "select does not accept Unit"
  unless yes.nominalField == no.nominalField do
    throwErrorAt site "select branches require the same nominal Field type"
  unless yes.nominalUInt == no.nominalUInt do
    throwErrorAt site "select branches require the same nominal UInt type"
  let {nominalUInt, nominalField, ..} := yes
  let (type, yes, no) ← joinScalars site yesSource noSource
    {yes with nominalUInt := none, nominalField := none}
    {no with nominalUInt := none, nominalField := none}
  pure {mergeLowered (.scalar type) (.select condition.term yes.term no.term)
    [condition, yes, no] with nominalUInt, nominalField}

private def checkArms (site : Syntax) (yes no : Lowered) : ExprM Unit := do
  unless yes.nominalField == no.nominalField do
    throwErrorAt site "conditional branches require the same nominal Field type"
  unless yes.nominalUInt == no.nominalUInt do
    throwErrorAt site "conditional branches require the same nominal UInt type"
  unless yes.nominalUIntFields == no.nominalUIntFields do
    throwErrorAt site "conditional branches require the same nominal UInt fields"
  match yes.type, no.type with
  | .scalar .native, .scalar (.uint _)
  | .scalar (.uint _), .scalar .native =>
    throwErrorAt site "mixed Field and UInt conditional arms require an explicit Field cast"
  | _, _ => pure ()

def lowerConditional (context : LowerContext) (expected : Option ResultType)
    (site condition yesSource noSource : TSyntax `nlexpr) : ExprM Lowered := do
  let predicate ← context.lower condition none Bool.false
  let predicate ← coerce condition predicate .bool
  let (yes, no) ← lowerArms context expected yesSource noSource
  checkArms site yes no
  let some (type, rebuilt) := commonResultType? yes.type no.type
    | refuseTypes site "conditional branches require a common type"
        (yesSource, yes.layoutType) (noSource, no.layoutType)
  let (yes, no) ← match type, rebuilt with
    | .composite target, Bool.true =>
      pure (← coerceAggregate context.callPrefix context.env site yes target,
        ← coerceAggregate context.callPrefix context.env site no target)
    | _, _ => pure (yes, no)
  let yesTerm ← lowerConditionalArm yesSource context.programName context.env yes
  let noTerm ← lowerConditionalArm noSource context.programName context.env no
  modify fun state => {state with requiresOutputViews := Bool.true}
  let result := mergeLowered type (.ite predicate.term yesTerm noTerm) [predicate, yes, no]
  pure {result with
    before := predicate.before
    nominalUInt := yes.nominalUInt
    nominalField := yes.nominalField
    nominalUIntFields := yes.nominalUIntFields}

end Noctium.Authoring.Internal
