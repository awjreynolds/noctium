import Noctium.Authoring.Expression.NumberJoin
import Noctium.Frontend.Surface.SourceText

namespace Noctium.Authoring.Internal
open Lean Elab Command Surface
open Noctium.Helpers

private def lowerAs (context : LowerContext) (source : TSyntax `nlexpr) (type : Ty) :
    ExprM Lowered := do
  if let `(nlexpr| $number:num) := source then
    if takesNumeral type then return ← numeralValue number type
  context.lower source none Bool.false

private def scalarOperands (site : Syntax) (left right : Lowered) : ExprM (Ty × Ty) := do
  let .scalar leftType := left.type | throwErrorAt site "arithmetic does not accept Unit"
  let .scalar rightType := right.type | throwErrorAt site "arithmetic does not accept Unit"
  pure (leftType, rightType)

private def nominalArithmetic? (site : Syntax) (operation : ScalarPolicy.Binary)
    (left right : Lowered) : ExprM (Option Lowered) := do
  let (leftType, rightType) ← scalarOperands site left right
  if left.nominalField.isSome || right.nominalField.isSome then
    unless left.nominalField == right.nominalField do
      throwErrorAt site "nominal Field arithmetic requires matching nominal operands"
    unless leftType == .native && rightType == .native do
      throwErrorAt site "nominal Field arithmetic operands do not match their field representation"
    return some {mergeLowered (.scalar .native) (.binary operation left.term right.term)
      [left, right] with nominalField := left.nominalField}
  unless left.nominalUInt.isSome || right.nominalUInt.isSome do return none
  unless left.nominalUInt == right.nominalUInt do
    throwErrorAt site "nominal UInt arithmetic requires matching nominal operands"
  let some nominal := left.nominalUInt | return none
  let type := Ty.uint nominal.maximum
  unless leftType == type && rightType == type do
    throwErrorAt site "nominal UInt arithmetic operands do not match their declared bound"
  let result := mergeLowered (.scalar type)
    (.cast type (.binary operation left.term right.term)) [left, right]
  let checks := s!"checked nominal UInt bound {nominal.name}" ::
    if operation == .sub then ["unsigned subtraction underflow"] else []
  return some {result with
    nominalUInt := some nominal
    generatedValidity := (result.generatedValidity ++ checks).eraseDups}

private def lowerArithmetic (context : LowerContext) (site : Syntax)
    (operation : ScalarPolicy.Binary) (leftSource rightSource : TSyntax `nlexpr) :
    ExprM Lowered := do
  let leftValue ← context.lower leftSource none Bool.false
  let rightValue ← context.lower rightSource none Bool.false
  let left ← if rightValue.type == .scalar .native then
      besideType leftSource leftValue rightValue.type
    else pure leftValue
  let right ← if leftValue.type == .scalar .native then
      besideType rightSource rightValue leftValue.type
    else pure rightValue
  let (leftType, rightType) ← scalarOperands site left right
  let result ← match ScalarPolicy.infer operation leftType.scalarKind rightType.scalarKind with
    | .ok .native => pure Ty.native
    | .ok (.uint maximum) => pure (.uint maximum)
    | .ok _ => throwErrorAt site "unsupported scalar arithmetic result"
    | .error message => throwErrorAt site message
  if let some nominal ← nominalArithmetic? site operation left right then return nominal
  let (left, right) ← if result == .native then
      pure (← coerce site left .native, ← coerce site right .native)
    else pure (left, right)
  let value := mergeLowered (.scalar result) (.binary operation left.term right.term) [left, right]
  let checks := match operation, leftType, rightType with
    | .sub, .uint _, .uint _ => ["unsigned subtraction underflow"]
    | _, _, _ => []
  pure {value with generatedValidity := (value.generatedValidity ++ checks).eraseDups}

private def lowerCast (context : LowerContext) (site : TSyntax `nlexpr)
    (target : TSyntax `nltype) (source : TSyntax `nlexpr) : ExprM Lowered := do
  let target ← readSourceScalarType target
  let value ← lowerAs context source target.type
  let converted := fun (term : Helpers.Term) => match target.nominalFieldName with
    | some nominal => Helpers.Term.castNominalField nominal term
    | none => .cast target.type term
  let result ← match value.type with
    | .composite (.enumeration id) => do
      let _ ← checkedFieldlessEnumMembers site (.enumeration id)
      unless takesNumeral target.type do
        throwErrorAt site "enum casts require a Native or UInt target"
      pure (mergeLowered (.scalar target.type) (converted (.project value.term .enumTag)) [value])
    | .scalar type => do
      if type.isJubjub || target.type.isJubjub then
        throwErrorAt site "Jubjub values require an explicitly supported curve route"
      if type.isBytes || target.type.isBytes then
        throwErrorAt site "byte strings do not support scalar casts"
      if target.nominalFieldName.isSome && type != .native then
        throwErrorAt site "nominal Field casts require a Native source"
      pure {value with type := .scalar target.type, term := converted value.term}
    | _ => throwErrorAt site "cannot cast Unit"
  pure {result with
    nominalUInt := target.nominalUInt
    nominalField := target.nominalFieldName
    generatedValidity := s!"checked cast {sourceText site}" :: result.generatedValidity}

private def lowerOrder (context : LowerContext) (site : Syntax) (comparison : TSyntax `nlorder)
    (left right : TSyntax `nlexpr) : ExprM Lowered := do
  let left ← context.lower left none Bool.false
  let right ← context.lower right none Bool.false
  let (.scalar (.uint _), .scalar (.uint _)) := (left.type, right.type)
    | throwErrorAt comparison "order comparison requires UInt operands"
  unless left.nominalUInt == right.nominalUInt do
    throwErrorAt site "order comparison requires matching nominal UInt operands"
  let (reverse, negate) := orderFlags comparison
  let first ← freshIterationRef "order"
  let left := {left with before := left.before ++ [.bind first left.type left.term]}
  let test := if reverse then Helpers.Term.ult right.term (.ref first)
    else Helpers.Term.ult (.ref first) right.term
  let result := if negate then Helpers.Term.eq test (.bool Bool.false) else test
  pure (mergeLowered (.scalar .bool) result [left, right])

private def lowerGate (context : LowerContext) (site : Syntax) (gate : Gate)
    (left right : TSyntax `nlexpr) : ExprM Lowered := do
  let left ← context.lower left none Bool.false
  let right ← context.lower right none Bool.false
  let (name, term) := match gate with
    | .conjunction => ("boolAnd", Helpers.Term.boolAnd left.term right.term)
    | .disjunction => ("boolOr", .boolOr left.term right.term)
    | .difference => ("boolXor", .boolXor left.term right.term)
  unless left.type == .scalar .bool && right.type == .scalar .bool do
    throwErrorAt site s!"{name} operands require Bool"
  pure (mergeLowered (.scalar .bool) term [left, right])

private def lowerShortCircuit (context : LowerContext) (site : Syntax)
    (operation : ShortCircuit) (left right : TSyntax `nlexpr) : ExprM Lowered := do
  let leftValue ← context.lower left none Bool.false
  let rightValue ← context.lower right none Bool.false
  unless leftValue.type == .scalar .bool && rightValue.type == .scalar .bool do
    throwErrorAt site "short-circuit operands require Bool"
  let rightTerm ← lowerConditionalArm right context.programName context.env rightValue
  let term := match operation with
    | .andThen => Helpers.Term.andThen leftValue.term rightTerm
    | .orElse => .orElse leftValue.term rightTerm
  modify fun state => {state with requiresOutputViews := Bool.true}
  pure {mergeLowered (.scalar .bool) term [leftValue, rightValue] with before := leftValue.before}

def lowerNumber (context : LowerContext) (expected : Option ResultType)
    (site : TSyntax `nlexpr) : Number (TSyntax `nlexpr) → ExprM Lowered
  | .literal value => match expected with
    | some (.scalar .native) => numeralValue value .native
    | some (.scalar (.uint maximum)) => numeralValue value (.uint maximum)
    | _ => numeralValue value (.uint value.getNat)
  | .boolean value => pure {type := .scalar .bool, term := .bool value}
  | .uint value =>
    match ScalarPolicy.validate (.uint value.getNat) with
    | .error message => throwErrorAt site message
    | .ok _ => pure {type := .scalar (.uint value.getNat), term := .uint value.getNat value.getNat}
  | .arithmetic operation left right => lowerArithmetic context site operation left right
  | .inverse _ => throwErrorAt site "unsupported readable witness expression"
  | .cast target value => lowerCast context site target value
  | .order comparison left right => lowerOrder context site comparison left right
  | .equal left right => lowerEqual context site left right
  | .gate gate left right => lowerGate context site gate left right
  | .negation value => do
    let value ← context.lower value none Bool.false
    unless value.type == .scalar .bool do
      throwErrorAt site "boolNot operand requires Bool"
    pure (mergeLowered (.scalar .bool) (.boolXor value.term (.bool Bool.true)) [value])
  | .shortCircuit operation left right => lowerShortCircuit context site operation left right
  | .select condition yes no => lowerSelect context site condition yes no
  | .conditional _ condition yes no => lowerConditional context expected site condition yes no

end Noctium.Authoring.Internal
