import Noctium.Verification.FlatRoot
import Noctium.Verification.GenericStateCellAdmission
import Noctium.Verification.GenericStateEvaluationCanonical
import Noctium.Verification.GenericStateOps
import Noctium.Verification.GenericStateWriteEvaluation
import Noctium.Verification.ScalarCellSourceReads
import Noctium.Verification.ScalarNormalization

namespace Noctium.Verification.ScalarCellOperationAdmission

open Backend GenericStateCellAdmission GenericStateOps ScalarNormalization

theorem scalarCellReadExpression_admitted {ty : Ty}
    (scalar : ScalarCellType ty) (destination : String) :
    ScalarExpression (scalarCellReadExpression scalar destination) := by
  cases scalar with
  | native => exact ScalarExpression.ref destination .native
  | bool =>
    exact ScalarExpression.cast (.ref (ty := .bool) destination) .bool .native
      (ScalarExpression.ref destination .bool)
  | uint maximum _ =>
    exact ScalarExpression.cast (.ref (ty := .uint maximum) destination) (.uint maximum) .native
      (ScalarExpression.ref destination (.uint maximum))

theorem scalarCellWriteExpression_admitted {ty : Ty}
    (scalar : ScalarCellType ty) (expression : Expr ty)
    (admitted : ScalarExpression expression) :
    ScalarExpression (scalarCellWriteExpression scalar expression) := by
  cases scalar with
  | native => exact admitted
  | bool =>
    exact ScalarExpression.select expression (.native 1) (.native 0) .native admitted
      (ScalarExpression.native 1) (ScalarExpression.native 0)
  | uint maximum _ =>
    exact ScalarExpression.cast expression (.uint maximum) .native admitted

theorem aligned_slotKey_admitted (slot : Nat) :
    ∀ field ∈ (Impact.slotKey slot).fields, ScalarExpression field := by
  intro field member
  simp only [Impact.Aligned.fields, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl <;> exact ScalarExpression.native _

private theorem native_list_admitted (values : List Nat) :
    ∀ field ∈ values.map (fun value => (Expr.native value : Impact.Scalar)),
      ScalarExpression field := by
  intro field member
  obtain ⟨value, _, rfl⟩ := List.mem_map.mp member
  exact ScalarExpression.native value

theorem native_prefix_expression_admitted (values : List Nat)
    (expression : Expr .native) (expressionAdmitted : ScalarExpression expression) :
    ∀ field ∈ values.map (fun value => (Expr.native value : Impact.Scalar)) ++ [expression],
      ScalarExpression field := by
  intro field member
  rcases List.mem_append.mp member with prefixMember | finalMember
  · exact native_list_admitted values field prefixMember
  · simp only [List.mem_singleton] at finalMember
    subst field
    exact expressionAdmitted

theorem index_fields_admitted (slot : Nat) (pushPath : Bool) :
    ∀ field ∈ (Impact.Op.index slot pushPath).fields, ScalarExpression field := by
  simpa [Impact.Op.fields, Impact.Op.fieldGroups, Impact.slotKey, Impact.Aligned.fields] using
    (native_list_admitted [if pushPath then 0x70 else 0x50, 1, 1, slot])

theorem dup_fields_admitted :
    ∀ field ∈ Impact.Op.dup.fields, ScalarExpression field := by
  intro field member
  simp only [Impact.Op.fields, Impact.Op.fieldGroups, List.flatten_singleton, List.mem_singleton] at member
  subst field
  exact ScalarExpression.native 0x30

/-- Every field of an operand, its alignment included, is in the scalar fragment. -/
def AlignedAdmitted (aligned : Impact.Aligned) : Prop :=
  ∀ field ∈ aligned.fields, ScalarExpression field

theorem aligned_field_admitted {expression : Expr .native}
    (admitted : ScalarExpression expression) : AlignedAdmitted (.field expression) := by
  simpa [AlignedAdmitted, Impact.Aligned.fields] using
    native_prefix_expression_admitted [1, Field.modulus - 2] expression admitted

theorem aligned_sized_admitted (width : Nat) {expression : Expr .native}
    (admitted : ScalarExpression expression) : AlignedAdmitted (.sized width expression) := by
  simpa [AlignedAdmitted, Impact.Aligned.fields] using
    native_prefix_expression_admitted [1, width] expression admitted

theorem aligned_stored_admitted (ty : Ty) {expression : Expr .native}
    (admitted : ScalarExpression expression) :
    AlignedAdmitted (Impact.storedAligned ty expression) := by
  unfold Impact.storedAligned
  cases ty.storedWidth with
  | none => exact aligned_field_admitted admitted
  | some width => exact aligned_sized_admitted width admitted

private theorem stored_fits {ty : Ty} {expression : Expr .native} (ctx : EvalContext)
    (env : EvalEnv)
    (canonical : ∀ number, expression.eval ctx env = .ok number →
      ∃ value : ty.Denote, Canonical ty value ∧ number = GenericStateEncoding.number ty value) :
    OperandFits ctx env (Impact.storedAligned ty expression) := by
  unfold Impact.storedAligned
  cases width : ty.storedWidth with
  | none => trivial
  | some count =>
    intro number evaluated
    obtain ⟨value, held, rfl⟩ := canonical number evaluated
    have fits := GenericStateWriteEvaluation.storedCell_fits held
    rwa [GenericStateEncoding.storedCell, NativeState.storedAlignment, width] at fits

private theorem cast_number {ctx : EvalContext} {env : EvalEnv} {ty : Ty}
    (kind : ScalarCellType ty) {source : Expr ty} (admitted : ScalarExpression source)
    (modulus : ctx.modulus = Field.modulus) {number : Nat}
    (evaluated : (Expr.cast .native source).eval ctx env = .ok number) :
    ∃ value : ty.Denote, Canonical ty value ∧
      number = GenericStateEncoding.number ty value := by
  cases found : source.eval ctx env with
  | error message =>
    simp only [Expr.eval, found, bind, Except.bind] at evaluated
    cases kind <;> cases (show Except.error message = Except.ok number from evaluated)
  | ok value =>
    have canonical := GenericStateEvaluationCanonical.expression_eval_canonical ctx env source
      admitted value modulus found
    refine ⟨value, canonical, Except.ok.inj (evaluated.symm.trans ?_)⟩
    obtain ⟨support⟩ := GenericStateWriteEvaluation.scalarType_of_canonical canonical
    have bound := scalar_number_canonical support value canonical
    cases kind <;> cases support <;>
      (simp only [Expr.eval, found, Bind.bind, Except.bind]
       exact ite_eq_left (modulus ▸ bound))

/-- Every value that a Cell or Map write stores fits the byte width of its type. -/
theorem write_operand_fits {ty : Ty} (kind : ScalarCellType ty) {source : Expr ty}
    (admitted : ScalarExpression source) (ctx : EvalContext) (env : EvalEnv)
    (modulus : ctx.modulus = Field.modulus) :
    OperandFits ctx env
      (Impact.storedAligned ty (scalarCellWriteExpression kind source)) := by
  apply stored_fits
  intro number evaluated
  cases kind with
  | native =>
    exact ⟨number, GenericStateEvaluationCanonical.expression_eval_canonical ctx env source
      admitted number modulus evaluated, rfl⟩
  | bool =>
    cases found : source.eval ctx env with
    | error message =>
      simp [scalarCellWriteExpression, Expr.eval, found, bind, Except.bind] at evaluated
    | ok value =>
      have projected := GenericStateWriteEvaluation.scalarProjection_eval .bool ctx env source
        value modulus found (GenericStateEvaluationCanonical.expression_eval_canonical ctx env
          source admitted value modulus found)
      exact ⟨value, GenericStateEvaluationCanonical.expression_eval_canonical ctx env source
        admitted value modulus found, Except.ok.inj (evaluated.symm.trans projected)⟩
  | uint maximum valid => exact cast_number (.uint maximum valid) admitted modulus evaluated

/-- Every value that a Cell or Map read observes fits the byte width of its type. -/
theorem read_operand_fits {ty : Ty} (kind : ScalarCellType ty) (destination : String)
    (ctx : EvalContext) (env : EvalEnv) (modulus : ctx.modulus = Field.modulus) :
    OperandFits ctx env
      (Impact.storedAligned ty (scalarCellReadExpression kind destination)) := by
  apply stored_fits
  intro number evaluated
  cases kind with
  | native =>
    exact ⟨number, GenericStateEvaluationCanonical.expression_eval_canonical ctx env _
      (.ref destination .native) number modulus evaluated, rfl⟩
  | bool => exact cast_number .bool (.ref destination .bool) modulus evaluated
  | uint maximum valid =>
    exact cast_number (.uint maximum valid) (.ref destination (.uint maximum)) modulus evaluated

private theorem prefixed_aligned_admitted (values : List Nat) {aligned : Impact.Aligned}
    (admitted : AlignedAdmitted aligned) :
    ∀ field ∈ values.map (fun value => (Expr.native value : Impact.Scalar)) ++ aligned.fields,
      ScalarExpression field := by
  intro field member
  rcases List.mem_append.mp member with prefixMember | alignedMember
  · exact native_list_admitted values field prefixMember
  · exact admitted field alignedMember

theorem popeq_fields_admitted {aligned : Impact.Aligned} (admitted : AlignedAdmitted aligned) :
    ∀ field ∈ (Impact.Op.popeq aligned).fields, ScalarExpression field := by
  simpa [Impact.Op.fields, Impact.Op.fieldGroups] using prefixed_aligned_admitted [0x0c] admitted

theorem push_fields_admitted {aligned : Impact.Aligned} (storage : Bool)
    (admitted : AlignedAdmitted aligned) :
    ∀ field ∈ (Impact.Op.push aligned storage).fields, ScalarExpression field := by
  simpa [Impact.Op.fields, Impact.Op.fieldGroups] using
    prefixed_aligned_admitted [if storage then 0x11 else 0x10, 1] admitted

theorem mapIndex_fields_admitted (slot : Nat) {key : Impact.Aligned}
    (admitted : AlignedAdmitted key) :
    ∀ field ∈ (Impact.Op.mapIndex slot key).fields, ScalarExpression field := by
  simpa [Impact.Op.fields, Impact.Op.fieldGroups, Impact.slotKey, Impact.Aligned.fields] using
    prefixed_aligned_admitted [0x51, 1, 1, slot] admitted

theorem insert_fields_admitted (levels : Nat) :
    ∀ field ∈ (Impact.Op.insert levels).fields, ScalarExpression field := by
  intro field member
  by_cases fits : levels < 16
  · simp [Impact.Op.fields, Impact.Op.fieldGroups, Impact.operandGroup, fits] at member
    subst field
    exact ScalarExpression.native (0x90 + levels)
  · simp [Impact.Op.fields, Impact.Op.fieldGroups, Impact.operandGroup, fits] at member

private theorem scalarOperation_groups_singleton {operation : Impact.Op}
    (supported : ScalarOperation operation) :
    operation.fieldGroups = [operation.fields] := by
  cases operation <;> simp_all [ScalarOperation, Impact.Op.fieldGroups, Impact.Op.fields]

theorem operation_groups_admitted (operation : Impact.Op)
    (supported : ScalarOperation operation)
    (fieldsAdmitted : ∀ field ∈ operation.fields, ScalarExpression field) :
    ∀ group ∈ operation.fieldGroups, ∀ field ∈ group, ScalarExpression field := by
  intro group groupMember field fieldMember
  rw [scalarOperation_groups_singleton supported] at groupMember
  simp only [List.mem_singleton] at groupMember
  subst group
  exact fieldsAdmitted field fieldMember

private theorem append_three_fields_admitted (before : List Impact.Op)
    (first second third : Impact.Op)
    (beforeAdmitted : ∀ operation ∈ before, ∀ group ∈ operation.fieldGroups,
      ∀ field ∈ group, ScalarExpression field)
    (firstSupported : ScalarOperation first)
    (secondSupported : ScalarOperation second)
    (thirdSupported : ScalarOperation third)
    (firstAdmitted : ∀ field ∈ first.fields, ScalarExpression field)
    (secondAdmitted : ∀ field ∈ second.fields, ScalarExpression field)
    (thirdAdmitted : ∀ field ∈ third.fields, ScalarExpression field) :
    ∀ operation ∈ before ++ [first, second, third],
      ∀ group ∈ operation.fieldGroups, ∀ field ∈ group, ScalarExpression field := by
  intro operation member
  rcases List.mem_append.mp member with old | added
  · exact beforeAdmitted operation old
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at added
    rcases added with firstEq | secondEq | thirdEq
    · subst operation
      exact operation_groups_admitted first firstSupported firstAdmitted
    · subst operation
      exact operation_groups_admitted second secondSupported secondAdmitted
    · subst operation
      exact operation_groups_admitted third thirdSupported thirdAdmitted

/-- Accepted scalar cell lowering preserves field admission across an existing
scalar-operation prefix and admits each newly emitted group from its exact
cell projection. -/
theorem append_scalar_cell_fields_admitted
    (state : List StateDecl) (effect : Effect)
    (source : ScalarCellEffect state effect)
    (operand : ScalarCellSourceReads.ScalarCellOperand effect)
    (before next : Impact.Plan)
    (accepted : Impact.appendEffect state effect before = .ok next)
    (previousSupported : ∀ operation ∈ before.operations, ScalarOperation operation)
    (previousAdmitted : ∀ operation ∈ before.operations, ∀ group ∈ operation.fieldGroups,
      ∀ field ∈ group, ScalarExpression field) :
    ∀ operation ∈ next.operations, ∀ group ∈ operation.fieldGroups,
      ∀ field ∈ group, ScalarExpression field := by
  cases source with
  | readCell name destination ty scalar declaration =>
    obtain ⟨slot, shape, _⟩ :=
      GenericStateCellAdmission.append_read_cell_scalar_supported state before next
        name destination ty scalar declaration accepted previousSupported
    have readAdmitted := scalarCellReadExpression_admitted scalar destination
    let first : Impact.Op := .dup
    let second : Impact.Op := .index slot
    let third : Impact.Op := .popeq
        (Impact.storedAligned ty (scalarCellReadExpression scalar destination))
    have exactShape : next.operations = before.operations ++ [first, second, third] := by
      simpa [first, second, third] using shape
    intro operation member
    rw [exactShape] at member
    exact append_three_fields_admitted before.operations first second third previousAdmitted
      (by simp [first, ScalarOperation]) (by simp [second, ScalarOperation])
      (scalarAligned_stored (widthAdmitted_of_cellType scalar)
        (scalarCellReadExpression scalar destination))
      (by simpa [first] using dup_fields_admitted)
      (by
        simpa [second] using index_fields_admitted slot false)
      (by
        simpa [third] using popeq_fields_admitted (aligned_stored_admitted ty readAdmitted))
      operation member
  | writeCell name ty expression scalar declaration =>
    have expressionAdmitted : ScalarExpression expression := by
      simpa [ScalarCellSourceReads.ScalarCellOperand] using operand
    obtain ⟨slot, shape, _⟩ :=
      GenericStateCellAdmission.append_write_cell_scalar_supported state before next
        name ty expression scalar declaration accepted previousSupported
    have writeAdmitted := scalarCellWriteExpression_admitted scalar expression expressionAdmitted
    let first : Impact.Op := .push (Impact.slotKey slot)
    let second : Impact.Op := .push
        (Impact.storedAligned ty (scalarCellWriteExpression scalar expression)) true
    let third : Impact.Op := .insert 1
    have exactShape : next.operations = before.operations ++ [first, second, third] := by
      simpa [first, second, third] using shape
    intro operation member
    rw [exactShape] at member
    exact append_three_fields_admitted before.operations first second third previousAdmitted
      (by simp [first, ScalarOperation, ScalarAligned])
      (scalarAligned_stored (widthAdmitted_of_cellType scalar)
        (scalarCellWriteExpression scalar expression))
      (by simp [third, ScalarOperation])
      (by
        simpa [first] using push_fields_admitted false (aligned_slotKey_admitted slot))
      (by
        simpa [second] using push_fields_admitted true (aligned_stored_admitted ty writeAdmitted))
      (by simpa [third] using insert_fields_admitted 1)
      operation member

private theorem slotKey_fits [FlatRoot state] {slot : Nat} (inside : slot < state.length)
    (storage : Bool) : Bounded (.push (Impact.slotKey slot) storage) := by
  intro ctx env modulus
  exact GenericStateOps.evalOp_operationFits
    (operation := .push (Impact.slotKey slot) storage)
    (by simp only [evalOp, evalAligned_slotKey ctx env slot modulus
      (FlatRoot.slot_small inside)]; rfl)

/-- The operands that a cell effect appends fit their byte widths. -/
theorem append_scalar_cell_bounded
    (state : List StateDecl) [FlatRoot state] (effect : Effect)
    (source : ScalarCellEffect state effect)
    (operand : ScalarCellSourceReads.ScalarCellOperand effect)
    (before next : Impact.Plan)
    (accepted : Impact.appendEffect state effect before = .ok next)
    (previousSupported : ∀ operation ∈ before.operations, ScalarOperation operation)
    (previousBounded : ∀ operation ∈ before.operations, Bounded operation) :
    ∀ operation ∈ next.operations, Bounded operation := by
  cases source with
  | readCell name destination ty scalar declaration =>
    obtain ⟨slot, shape, _⟩ :=
      GenericStateCellAdmission.append_read_cell_scalar_supported state before next
        name destination ty scalar declaration accepted previousSupported
    simp only [shape, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    exact ⟨previousBounded, fun _ _ _ => trivial, fun _ _ _ => trivial,
      read_operand_fits scalar destination⟩
  | writeCell name ty expression scalar declaration =>
    have expressionAdmitted : ScalarExpression expression := by
      simpa [ScalarCellSourceReads.ScalarCellOperand] using operand
    obtain ⟨slot, shape, _⟩ :=
      GenericStateCellAdmission.append_write_cell_scalar_supported state before next
        name ty expression scalar declaration accepted previousSupported
    simp only [shape, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    exact ⟨previousBounded,
      slotKey_fits (GenericStateWriteEvaluation.written_slot_lt accepted shape) false,
      write_operand_fits scalar expressionAdmitted,
      fun _ _ _ => trivial⟩

end Noctium.Verification.ScalarCellOperationAdmission
