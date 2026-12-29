import Noctium.Verification.ImpactExpressionSoundness
import Noctium.Verification.ImpactWireSoundness

namespace Noctium.Verification.ImpactExpressionSchedule

open Lean Backend ImpactWireDecoder ImpactWireSoundness
open ImpactExpressionMatch ScalarNormalization

/-- Scalar admission required for an expression operand. Literal bits need no
separate admission, and other alignments are outside the scalar fragment. -/
def ScalarAlignedAdmission : Impact.Aligned → Prop
  | .field value | .sized _ value => ScalarExpression value
  | .bitExpr value => ScalarExpression value
  | _ => True

/-- Scalar admission required for expression-bearing operations in the
projected Impact fragment. -/
def ScalarOperandAdmission : Impact.Op → Prop
  | .mapIndex _ value | .push value _ | .popeq value => ScalarAlignedAdmission value
  | _ => True

/-- A typed operand matches the alignment and raw JSON of its projection. -/
def TypedAlignedMatches : Impact.Aligned → String → Json → Prop
  | .field value, alignment, raw => alignment = "field" ∧ Matches value raw
  | .sized width value, alignment, raw => alignment = s!"bytes:{width}" ∧ Matches value raw
  | .bit value, alignment, raw => alignment = "bit" ∧ Matches (.bool value) raw
  | .bitExpr value, alignment, raw => alignment = "bit" ∧ Matches value raw
  | _, _, _ => False

/-- Each admitted typed operand matches the alignment and raw JSON of the
projected operation. -/
def TypedOperandMatches : Impact.Op → Operation → Prop
  | .mapIndex _ key, .index _ Bool.false (some (alignment, raw)) =>
      TypedAlignedMatches key alignment raw
  | .push value _, .push _ alignment raw => TypedAlignedMatches value alignment raw
  | .popeq value, .popeq alignment raw => TypedAlignedMatches value alignment raw
  | .dup, .dup | .index _ _, .index _ _ none | .member, .member | .insert _, .insert _ => True
  | _, _ => False

private def activityGuardAt (plan : Impact.Plan) (index : Nat) : Option (Expr .bool) :=
  plan.activityGuards[index]?.getD none

/-- A source guard matches the exact optional JSON value retained by the
schedule item decoded from the native plan. -/
def GuardMatches (guard : Option (Expr .bool)) (raw : Option Json) : Prop :=
  match guard, raw with
  | none, none => True
  | some expression, some encoded => Matches expression encoded
  | _, _ => False

def ScheduleGuardMatches (plan : Impact.Plan) (index : Nat) : Prop :=
  GuardMatches (activityGuardAt plan index)
    ((activityGuardAt plan index).map NativeExpression.toJson)

private theorem projects_typedAlignedMatches {value : Impact.Aligned} {alignment : String}
    {raw : Json} (aligned : ProjectsAligned value alignment raw)
    (admitted : ScalarAlignedAdmission value) : TypedAlignedMatches value alignment raw := by
  cases aligned with
  | field value => exact ⟨rfl, ImpactExpressionSoundness.matches_toJson admitted⟩
  | sized width value => exact ⟨rfl, ImpactExpressionSoundness.matches_toJson admitted⟩
  | bit value =>
      exact ⟨rfl, ImpactExpressionSoundness.matches_toJson (ScalarExpression.bool value)⟩
  | bitExpr value => exact ⟨rfl, ImpactExpressionSoundness.matches_toJson admitted⟩

theorem projects_typedOperandMatches {operation : Impact.Op} {projected : Operation}
    (projects : Projects operation projected)
    (admitted : ScalarOperandAdmission operation) :
    TypedOperandMatches operation projected := by
  cases projects with
  | mapIndex _ _ aligned _ => exact projects_typedAlignedMatches aligned admitted
  | push _ aligned => exact projects_typedAlignedMatches aligned admitted
  | popeq aligned => exact projects_typedAlignedMatches aligned admitted
  | _ => trivial

theorem guardMatches_of_admission (plan : Impact.Plan) (index : Nat)
    (admitted : ∀ guard, activityGuardAt plan index = some guard →
      ScalarExpression guard) :
    ScheduleGuardMatches plan index := by
  unfold ScheduleGuardMatches GuardMatches
  cases selected : activityGuardAt plan index with
  | none => trivial
  | some guard =>
      simpa [selected] using
        ImpactExpressionSoundness.matches_toJson (admitted guard selected)

/-- Decode the production plan operations and retain a typed expression match
for every projected operand and activity guard at its original operation
index. Source scalar admission is explicit for each expression-bearing field. -/
theorem decode_nativePlanJson_operations_with_expression_matches
    (profile : TargetProfile) (contractName : Name) (state : List StateDecl)
    (ctor : Option Constructor) (ep : Entrypoint) (plan : Impact.Plan)
    (standaloneFile : _root_.Bool) {file : Lean.Name} (projected : Nat → Operation)
    (projects : ∀ op index, (op, index) ∈ plan.operations.zipIdx →
      Projects op (projected index))
    (operandsAdmitted : ∀ op index, (op, index) ∈ plan.operations.zipIdx →
      ScalarOperandAdmission op)
    (guardsAdmitted : ∀ op index, (op, index) ∈ plan.operations.zipIdx →
      ∀ guard, activityGuardAt plan index = some guard →
        ScalarExpression guard) :
    decodePlanOperations
        (Compiler.nativePlanJson profile contractName state ctor ep plan
          standaloneFile (declaration := file)) =
      .ok (projectedSchedule plan projected) ∧
    ∀ op index, (op, index) ∈ plan.operations.zipIdx →
      TypedOperandMatches op (projected index) ∧ ScheduleGuardMatches plan index := by
  have guardValid : ∀ op index, (op, index) ∈ plan.operations.zipIdx →
      ∀ guard, plan.activityGuards[index]?.getD none = some guard →
        (NativeExpression.toJson guard).isNull = Bool.false := by
    intro op index present guard selected
    exact ImpactExpressionSoundness.toJson_nonNull (guardsAdmitted op index present guard selected)
  constructor
  · exact ImpactWireSoundness.decode_nativePlanJson_operations profile contractName state
      ctor ep plan standaloneFile projected projects guardValid
  · intro op index present
    exact ⟨projects_typedOperandMatches (projects op index present)
        (operandsAdmitted op index present),
      guardMatches_of_admission plan index (guardsAdmitted op index present)⟩

end Noctium.Verification.ImpactExpressionSchedule
