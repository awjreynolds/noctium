import Noctium.Verification.ImpactExpressionAgreement
import Noctium.Verification.ImpactExpressionSchedule
import Noctium.Verification.GenericStateOps

namespace Noctium.Verification.ImpactOperationAgreement

open Lean Backend NativeRelation NativeState
open ImpactExpressionEvaluation ImpactExpressionAgreement ImpactExpressionSchedule
open ImpactWireDecoder ImpactWireSoundness ScalarNormalization
open ImpactReferenceEvaluation

/-- Validation required by a scalar operand. -/
def SourceAlignedValid (types : TypeEnv) : Impact.Aligned → Prop
  | .field value | .sized _ value =>
      value.validate Capabilities.scalarFragment types = .ok ()
  | .bitExpr value => value.validate Capabilities.scalarFragment types = .ok ()
  | _ => True

/-- Validation required by each expression-bearing scalar operation. -/
def SourceOperandsValid (types : TypeEnv) : Impact.Op → Prop
  | .mapIndex _ value | .push value _ | .popeq value => SourceAlignedValid types value
  | _ => True

/-- Convert the JSON evaluator's scalar value to the cell selected by the wire
alignment. A field expression cannot become a bit cell, or the reverse. A value
that does not fit its byte width has no cell. -/
private def alignedValue : String → Value → Option NativeState.Cell
  | "field", .native value => some (NativeState.field (scalar value))
  | "bit", .bool value => some (NativeState.boolean value)
  | alignment, .native value =>
      (byteAlignmentWidth alignment).bind fun width =>
        let held := NativeState.sized width (scalar value)
        if held.Fits then some held else none
  | _, _ => none

def evaluateAligned (fuel : Nat) (ctx : EvalContext) (env : EvalEnv)
    (alignment : String) (raw : Json) : Option NativeState.Cell :=
  (ImpactExpressionEvaluation.evaluate fuel ctx env raw).bind (alignedValue alignment)

/-- Interpret one operation recovered from the native wire. Unsupported or
malformed operation shapes and rejected operands return none. -/
def evaluateOperation (fuel : Nat) (ctx : EvalContext) (env : EvalEnv) :
    ImpactWireDecoder.Operation → Option NativeState.Op
  | .dup => some .dup
  | .index slot pushPath none =>
      if slot < 2 ^ 32 then some (.index slot pushPath) else none
  | .index slot Bool.false (some (alignment, raw)) => do
      if slot < 2 ^ 32 then pure () else none
      let key ← evaluateAligned fuel ctx env alignment raw
      some (.mapIndex slot key)
  | .index _ Bool.true (some _) => none
  | .push storage alignment raw => do
      let value ← evaluateAligned fuel ctx env alignment raw
      some (.push value storage)
  | .popeq alignment raw => do
      let value ← evaluateAligned fuel ctx env alignment raw
      some (.popeq value)
  | .member => some .member
  | .insert depth =>
      if depth < 2 ^ 8 then some (.insert depth) else none

private theorem evaluateField_toJson (ctx : EvalContext)
    (modulus : ctx.modulus = Field.modulus) (expression : Expr .native)
    (supported : ScalarExpression expression) :
    ∃ minimum, ∀ fuel, minimum ≤ fuel → ∀ types env,
      expression.validate Capabilities.scalarFragment types = .ok () →
      TypedScalarEnv types env →
      evaluateAligned fuel ctx env "field" (NativeExpression.toJson expression) =
        (GenericStateOps.evalAligned ctx env (.field expression)).toOption := by
  obtain ⟨minimum, agrees⟩ := ImpactExpressionAgreement.evaluate_toJson
    ctx modulus supported
  refine ⟨minimum, ?_⟩
  intro fuel enough types env valid typed
  unfold evaluateAligned
  rw [agrees fuel enough types env valid typed]
  cases evaluated : expression.eval ctx env <;>
    simp [alignedValue, GenericStateOps.evalAligned,
      evaluated, Except.toOption, Except.map, Functor.map, Value.pack]

private theorem evaluateBitExpr_toJson (ctx : EvalContext)
    (modulus : ctx.modulus = Field.modulus) (expression : Expr .bool)
    (supported : ScalarExpression expression) :
    ∃ minimum, ∀ fuel, minimum ≤ fuel → ∀ types env,
      expression.validate Capabilities.scalarFragment types = .ok () →
      TypedScalarEnv types env →
      evaluateAligned fuel ctx env "bit" (NativeExpression.toJson expression) =
        (GenericStateOps.evalAligned ctx env (.bitExpr expression)).toOption := by
  obtain ⟨minimum, agrees⟩ := ImpactExpressionAgreement.evaluate_toJson
    ctx modulus supported
  refine ⟨minimum, ?_⟩
  intro fuel enough types env valid typed
  unfold evaluateAligned
  rw [agrees fuel enough types env valid typed]
  cases evaluated : expression.eval ctx env <;>
    simp [alignedValue, GenericStateOps.evalAligned,
      evaluated, Except.toOption, Except.map, Functor.map, Value.pack]

private theorem evaluateBitLiteral_toJson (ctx : EvalContext)
    (modulus : ctx.modulus = Field.modulus) (value : _root_.Bool) :
    ∃ minimum, ∀ fuel, minimum ≤ fuel → ∀ types env,
      TypedScalarEnv types env →
      evaluateAligned fuel ctx env "bit" (NativeExpression.toJson (.bool value)) =
        (GenericStateOps.evalAligned ctx env (.bit value)).toOption := by
  obtain ⟨minimum, agrees⟩ := evaluateBitExpr_toJson ctx modulus (.bool value)
    (ScalarExpression.bool value)
  refine ⟨minimum, ?_⟩
  intro fuel enough types env typed
  rw [agrees fuel enough types env (by simp [Expr.validate]) typed]
  simp [GenericStateOps.evalAligned, Expr.eval, Except.toOption,
    Except.map, Functor.map] <;> rfl

private theorem alignedValue_sized {width : Nat} (fits : 0 < width ∧ width ≤ 32) (value : Nat) :
    alignedValue s!"bytes:{width}" (.native value) =
      if (NativeState.sized width (scalar value)).Fits then
        some (NativeState.sized width (scalar value)) else none := by
  have found := byteAlignmentWidth_render fits
  have decoded : ∀ alignment, byteAlignmentWidth alignment = some width →
      alignedValue alignment (.native value) =
        if (NativeState.sized width (scalar value)).Fits then
          some (NativeState.sized width (scalar value)) else none := by
    intro alignment same
    unfold alignedValue
    split
    · next equal _ =>
        exact absurd same (by simp [show byteAlignmentWidth "field" = none by decide])
    · next equal => cases equal
    · next equal => cases equal; simp [same]
    · simp_all
  exact decoded _ found

private theorem evaluateSized_toJson (ctx : EvalContext)
    (modulus : ctx.modulus = Field.modulus) {width : Nat} (fits : 0 < width ∧ width ≤ 32)
    (expression : Expr .native) (supported : ScalarExpression expression) :
    ∃ minimum, ∀ fuel, minimum ≤ fuel → ∀ types env,
      expression.validate Capabilities.scalarFragment types = .ok () →
      TypedScalarEnv types env →
      evaluateAligned fuel ctx env s!"bytes:{width}" (NativeExpression.toJson expression) =
        (GenericStateOps.evalAligned ctx env (.sized width expression)).toOption := by
  obtain ⟨minimum, agrees⟩ := ImpactExpressionAgreement.evaluate_toJson
    ctx modulus supported
  refine ⟨minimum, ?_⟩
  intro fuel enough types env valid typed
  unfold evaluateAligned
  rw [agrees fuel enough types env valid typed]
  cases evaluated : expression.eval ctx env with
  | error message =>
    simp [GenericStateOps.evalAligned, evaluated, Except.toOption, bind, Except.bind]
  | ok value =>
    change alignedValue s!"bytes:{width}" (.native value) = _
    rw [alignedValue_sized fits]
    simp only [GenericStateOps.evalAligned, evaluated, bind, Except.bind]
    split <;> rfl

private theorem evaluateAligned_projects (ctx : EvalContext)
    (modulus : ctx.modulus = Field.modulus) {value : Impact.Aligned} {alignment : String}
    {raw : Json} (projects : ProjectsAligned value alignment raw)
    (admitted : ScalarAlignedAdmission value) :
    ∃ minimum, ∀ fuel, minimum ≤ fuel → ∀ types env,
      SourceAlignedValid types value → TypedScalarEnv types env →
      evaluateAligned fuel ctx env alignment raw =
        (GenericStateOps.evalAligned ctx env value).toOption := by
  cases projects with
  | field value => exact evaluateField_toJson ctx modulus value admitted
  | sized width value fits => exact evaluateSized_toJson ctx modulus fits value admitted
  | bitExpr value => exact evaluateBitExpr_toJson ctx modulus value admitted
  | bit value =>
      obtain ⟨minimum, agrees⟩ := evaluateBitLiteral_toJson ctx modulus value
      exact ⟨minimum, fun fuel enough types env _ typed => agrees fuel enough types env typed⟩

private theorem toOption_bind {α β : Type} (value : Except String α)
    (f : α → β) :
    (value.bind fun x => Except.pure (f x)).toOption =
      value.toOption.bind (fun x => some (f x)) := by
  cases value <;> rfl

/-- The decoded operation evaluator has the same exact optional result as the
source scalar VM. The equality covers both successful evaluation and every
operand rejection. -/
theorem evaluateOperation_projects (ctx : EvalContext)
    (modulus : ctx.modulus = Field.modulus)
    {operation : Impact.Op} {projected : ImpactWireDecoder.Operation}
    {types : TypeEnv} {env : EvalEnv}
    (projects : ImpactWireSoundness.Projects operation projected)
    (admitted : ScalarOperandAdmission operation)
    (valid : SourceOperandsValid types operation)
    (typed : TypedScalarEnv types env) :
    ∃ minimum, ∀ fuel, minimum ≤ fuel →
      evaluateOperation fuel ctx env projected =
        (GenericStateOps.evalOp ctx env operation).toOption := by
  cases projects with
  | dup =>
      refine ⟨0, ?_⟩
      intro fuel enough
      rfl
  | index slot path fits =>
      refine ⟨0, ?_⟩
      intro fuel enough
      simp [evaluateOperation, GenericStateOps.evalOp, fits] <;> rfl
  | mapIndex slot fits aligned nonNull =>
      obtain ⟨minimum, agrees⟩ := evaluateAligned_projects ctx modulus aligned admitted
      refine ⟨minimum, ?_⟩
      intro fuel enough
      simp [evaluateOperation, agrees fuel enough types env valid typed, GenericStateOps.evalOp,
        Bind.bind, Pure.pure, fits]
      exact (toOption_bind _ _).symm
  | push storage aligned =>
      obtain ⟨minimum, agrees⟩ := evaluateAligned_projects ctx modulus aligned admitted
      refine ⟨minimum, ?_⟩
      intro fuel enough
      simp [evaluateOperation, agrees fuel enough types env valid typed, GenericStateOps.evalOp,
        Bind.bind, Pure.pure]
      exact (toOption_bind _ _).symm
  | popeq aligned =>
      obtain ⟨minimum, agrees⟩ := evaluateAligned_projects ctx modulus aligned admitted
      refine ⟨minimum, ?_⟩
      intro fuel enough
      simp [evaluateOperation, agrees fuel enough types env valid typed, GenericStateOps.evalOp,
        Bind.bind, Pure.pure]
      exact (toOption_bind _ _).symm
  | «member» =>
      refine ⟨0, ?_⟩
      intro fuel enough
      rfl
  | «insert» depth fits =>
      refine ⟨0, ?_⟩
      intro fuel enough
      simp [evaluateOperation, GenericStateOps.evalOp, fits] <;> rfl

end Noctium.Verification.ImpactOperationAgreement
