import Noctium.Verification.ImpactOperationAgreement
import Noctium.Verification.ScalarExpressionAdmission

namespace Noctium.Verification.ImpactOperandValidation

open Lean Backend ImpactOperationAgreement ScalarNormalization
open ImpactExpressionSchedule ScalarExpressionAdmission

private theorem firstBindSuccess {α β : Type} (first : Except String α)
    (rest : α → Except String β) {result : β}
    (accepted : first.bind rest = .ok result) :
    ∃ value, first = .ok value := by
  cases first with
  | error message => simp [Except.bind] at accepted
  | ok value => exact ⟨value, rfl⟩

private theorem select_condition_valid {types : TypeEnv} {condition : Expr .bool}
    {yes no : Expr .native}
    (valid : (Expr.select condition yes no).validate Capabilities.crypto types = .ok ()) :
    condition.validate Capabilities.crypto types = .ok () := by
  have valid' :
      (condition.validate Capabilities.crypto types).bind (fun _ =>
        (yes.validate Capabilities.crypto types).bind (fun _ =>
          no.validate Capabilities.crypto types)) = .ok () := by
    simpa [Expr.validate, Capabilities.crypto, Ty.isJubjub, Ty.isBytes,
      Ty.isForeign, Bind.bind, Except.bind] using valid
  obtain ⟨value, conditionValid⟩ :=
    firstBindSuccess (condition.validate Capabilities.crypto types) (fun _ =>
      (yes.validate Capabilities.crypto types).bind (fun _ =>
        no.validate Capabilities.crypto types)) valid'
  cases value
  exact conditionValid

private theorem sourceAlignedValid_of_fields (types : TypeEnv) (value : Impact.Aligned)
    (valid : ∀ field ∈ value.fields, field.validate Capabilities.crypto types = .ok ()) :
    ImpactOperationAgreement.SourceAlignedValid types value := by
  cases value with
  | field expression | sized _ expression =>
      change expression.validate Capabilities.scalarFragment types = .ok ()
      exact valid expression (by simp [Impact.Aligned.fields])
  | bitExpr expression =>
      change expression.validate Capabilities.scalarFragment types = .ok ()
      have selectorValid :
          (Expr.select expression (.native 1) (.native 0)).validate
            Capabilities.crypto types = .ok () :=
        valid (.select expression (.native 1) (.native 0)) (by simp [Impact.Aligned.fields])
      simpa [Capabilities.scalarFragment] using select_condition_valid selectorValid
  | _ => trivial

/-- Every scalar source operand is valid when all encoded fields validate.
For boolean expressions, the condition appears inside the encoded Native
selector, so validation of that field supplies the operand's validation. -/
theorem sourceOperandsValid_of_fields (types : TypeEnv) (operation : Impact.Op)
    (valid : ∀ field ∈ operation.fields,
      field.validate Capabilities.crypto types = .ok ()) :
    ImpactOperationAgreement.SourceOperandsValid types operation := by
  cases operation with
  | mapIndex slot value =>
      exact sourceAlignedValid_of_fields types value fun field inside =>
        valid field (by simp [Impact.Op.fields, Impact.Op.fieldGroups, inside])
  | push value storage =>
      exact sourceAlignedValid_of_fields types value fun field inside =>
        valid field (by simp [Impact.Op.fields, Impact.Op.fieldGroups, inside])
  | popeq value =>
      exact sourceAlignedValid_of_fields types value fun field inside =>
        valid field (by simp [Impact.Op.fields, Impact.Op.fieldGroups, inside])
  | _ => trivial

private def alignedSupported : Impact.Aligned → _root_.Bool
  | .field expression | .sized _ expression => (certify expression).isSome
  | .bitExpr expression => (certify expression).isSome
  | _ => _root_.Bool.true

/-- Check only the source expression admissions used by the scalar Impact
fragment. Opcode and plan-shape acceptance remain separate checks. -/
def operandsSupported : Impact.Op → _root_.Bool
  | .mapIndex _ value | .push value _ | .popeq value => alignedSupported value
  | _ => _root_.Bool.true

private theorem scalarExpression_of_certified {ty : Ty} {expression : Expr ty}
    (checked : (certify expression).isSome = _root_.Bool.true) :
    ScalarExpression expression := by
  cases certificate : certify expression with
  | none => simp [certificate] at checked
  | some certified => exact certified.down

private theorem sourceAlignedAdmitted_of_check (value : Impact.Aligned)
    (checked : alignedSupported value = _root_.Bool.true) : ScalarAlignedAdmission value := by
  cases value with
  | field expression | sized _ expression | bitExpr expression =>
      exact scalarExpression_of_certified checked
  | _ => trivial

/-- A successful checker result provides exactly the operand admissions used
by source-to-wire projection. -/
theorem sourceOperandsAdmitted_of_check (operation : Impact.Op)
    (checked : operandsSupported operation = _root_.Bool.true) :
    ScalarOperandAdmission operation := by
  cases operation with
  | mapIndex _ value | push value _ | popeq value =>
      exact sourceAlignedAdmitted_of_check value checked
  | _ => trivial

end Noctium.Verification.ImpactOperandValidation
