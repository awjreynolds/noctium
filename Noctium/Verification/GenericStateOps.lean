import Noctium.Backend.Impact
import Noctium.Verification.NativeState

namespace Noctium.Verification.GenericStateOps
open Backend NativeRelation NativeState

private theorem scalar_one_eq : scalar 1 = one := by
  apply Fin.ext
  decide

def ScalarAligned : Impact.Aligned → Prop
  | .field _ | .bit _ | .bitExpr _ => True
  | .sized width _ => 0 < width ∧ width ≤ 32
  | _ => False

/-- The independent scalar VM models only the operations represented by
`NativeState.Op`. Keep the supported fragment explicit so newer ledger and
cryptographic operations fail closed instead of acquiring placeholder
semantics. -/
def ScalarOperation : Impact.Op → Prop
  | .dup | .index _ _ | .member | .insert _ => True
  | .mapIndex _ value | .push value _ | .popeq value => ScalarAligned value
  | _ => False

/-- The cell of an operand. A value that needs more bytes than its alignment
names has none, as on the ledger. -/
def evalAligned (ctx : EvalContext) (env : EvalEnv) : Impact.Aligned → Except String Cell
  | .field expression => do
    pure (field (scalar (← expression.eval ctx env)))
  | .bit value => pure (boolean value)
  | .bitExpr expression => boolean <$> expression.eval ctx env
  | .sized width expression => do
    let held := sized width (scalar (← expression.eval ctx env))
    if held.Fits then pure held else throw "the value does not fit its byte width"
  | _ => .error "unsupported Impact alignment in scalar state interpreter"

/-- Dynamic membership results keep the byte-aligned Bool cell used by the
ledger VM instead of being reinterpreted as a field cell. -/
theorem evalAligned_bitExpr (ctx : EvalContext) (env : EvalEnv)
    (expression : Expr .bool) :
    evalAligned ctx env (.bitExpr expression) = boolean <$> expression.eval ctx env := rfl

example (ctx : EvalContext) (env : EvalEnv) :
    evalAligned ctx env (.bitExpr (.bool true)) = .ok (boolean true) := by
  simp [evalAligned, Expr.eval, Except.map, Functor.map]

example (ctx : EvalContext) (env : EvalEnv) :
    evalAligned ctx env (.bitExpr (.bool false)) = .ok (boolean false) := by
  simp [evalAligned, Expr.eval, Except.map, Functor.map]

/-- One byte holds 255 and not 256. -/
example (ctx : EvalContext) (env : EvalEnv) (modulus : ctx.modulus = Field.modulus) :
    evalAligned ctx env (.sized 1 (.native 255)) = .ok (sized 1 (scalar 255)) := by
  have fits : (sized 1 (scalar 255)).Fits := by decide
  simp [evalAligned, Expr.eval, modulus, Field.modulus, bind, Except.bind, pure, Except.pure, fits]

example (ctx : EvalContext) (env : EvalEnv) (modulus : ctx.modulus = Field.modulus) :
    evalAligned ctx env (.sized 1 (.native 256)) =
      .error "the value does not fit its byte width" := by
  have wide : ¬ (sized 1 (scalar 256)).Fits := by decide
  simp [evalAligned, Expr.eval, modulus, Field.modulus, bind, Except.bind, pure, Except.pure, wide]
  rfl

/-- Interpret a symbolic Impact operation with the same source environment
used by the ordered effect evaluator. Evaluation errors reject the native
schedule instead of inventing a field value. -/
def evalOp (ctx : EvalContext) (env : EvalEnv) : Impact.Op → Except String Op
  | .dup => pure .dup
  | .index slot path => pure (.index slot path)
  | .mapIndex slot key => do
    pure (.mapIndex slot (← evalAligned ctx env key))
  | .push value storage => do pure (.push (← evalAligned ctx env value) storage)
  | .popeq value => do pure (.popeq (← evalAligned ctx env value))
  | .member => pure .member
  | .insert levels => pure (.insert levels)
  | _ => .error "unsupported Impact operation in scalar state interpreter"

def evalPlan (ctx : EvalContext) (env : EvalEnv) (plan : Impact.Plan) :
    Except String (List Op) := plan.operations.mapM (evalOp ctx env)

/-- Native map keys arrive through Impact's field alignment. -/
theorem evalOp_mapIndex_field (ctx : EvalContext) (env : EvalEnv)
    (slot value : Nat) (key : Impact.Scalar)
    (evaluated : key.eval ctx env = .ok value) :
    evalOp ctx env (.mapIndex slot (.field key)) =
      .ok (.mapIndex slot (field (scalar value))) := by
  simp [evalOp, evalAligned, evaluated, Except.map, Functor.map]

/-- Bool and UInt map keys keep the byte width of their type. -/
theorem evalOp_mapIndex_sized (ctx : EvalContext) (env : EvalEnv)
    (slot width value : Nat) (key : Impact.Scalar)
    (fits : (sized width (scalar value)).Fits)
    (evaluated : key.eval ctx env = .ok value) :
    evalOp ctx env (.mapIndex slot (.sized width key)) =
      .ok (.mapIndex slot (sized width (scalar value))) := by
  simp [evalOp, evalAligned, fits, evaluated, bind, Except.bind, pure, Except.pure]

/-- Every operand that evaluates is a cell that the ledger accepts. -/
theorem evalAligned_fits {ctx : EvalContext} {env : EvalEnv} {aligned : Impact.Aligned}
    {held : Cell} (accepted : evalAligned ctx env aligned = .ok held) : held.Fits := by
  cases aligned with
  | field expression =>
    cases found : expression.eval ctx env <;> simp only [evalAligned, found] at accepted <;>
      cases accepted
    trivial
  | bit value => cases accepted; cases value <;> decide
  | bitExpr expression =>
    cases found : expression.eval ctx env with
    | error message => simp [evalAligned, found, Except.map, Functor.map] at accepted
    | ok value =>
      simp only [evalAligned, found, Except.map, Functor.map] at accepted
      cases accepted
      cases value <;> decide
  | sized width expression =>
    cases found : expression.eval ctx env with
    | error message => simp [evalAligned, found, bind, Except.bind] at accepted
    | ok value =>
      by_cases fits : (sized width (scalar value)).Fits
      · simp only [evalAligned, found, bind, Except.bind, fits, ite_true] at accepted
        cases accepted
        exact fits
      · simp [evalAligned, found, bind, Except.bind, fits] at accepted
  | _ => cases accepted

private theorem evalAligned_supported (ctx : EvalContext) (env : EvalEnv)
    (aligned : Impact.Aligned) (cell : Cell)
    (accepted : evalAligned ctx env aligned = .ok cell) : ScalarAligned aligned := by
  cases aligned with
  | field _ | bit _ | bitExpr _ => trivial
  | sized width expression =>
    cases found : expression.eval ctx env with
    | error message => simp [evalAligned, found, bind, Except.bind] at accepted
    | ok value =>
      by_cases fits : (sized width (scalar value)).Fits
      · exact ⟨fits.1, fits.2.1⟩
      · simp [evalAligned, found, bind, Except.bind, fits] at accepted
  | _ => cases accepted

/-- A stored scalar of the type has between 1 and 32 bytes. -/
def WidthAdmitted (ty : Ty) : Prop :=
  ∀ width, ty.storedWidth = some width → 0 < width ∧ width ≤ 32

theorem widthAdmitted_native : WidthAdmitted .native := by simp [WidthAdmitted, Ty.storedWidth]

theorem widthAdmitted_bool : WidthAdmitted .bool := by
  simp [WidthAdmitted, Ty.storedWidth]

theorem widthAdmitted_uint {maximum : Nat} (bound : maximum ≤ ScalarPolicy.maxUint) :
    WidthAdmitted (.uint maximum) := by
  intro width same
  cases same
  have small : Nat.log2 maximum < 256 := by
    by_cases zero : maximum = 0
    · subst zero; decide
    · exact (Nat.log2_lt zero).mpr (Nat.lt_of_le_of_lt bound (by decide))
  unfold unsignedByteWidth
  omega

/-- The byte width of a UInt type holds every value up to its maximum. -/
theorem unsignedByteWidth_fits {value maximum : Nat} (bound : value ≤ maximum) :
    value < 256 ^ unsignedByteWidth maximum := by
  have top : maximum < 2 ^ (Nat.log2 maximum + 1) := Nat.lt_log2_self
  have grows : 2 ^ (Nat.log2 maximum + 1) ≤ 2 ^ (8 * unsignedByteWidth maximum) :=
    Nat.pow_le_pow_right (by decide) (by unfold unsignedByteWidth; omega)
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  omega

theorem scalarAligned_stored {ty : Ty} (admitted : WidthAdmitted ty)
    (expression : Impact.Scalar) : ScalarAligned (Impact.storedAligned ty expression) := by
  unfold Impact.storedAligned
  cases width : ty.storedWidth with
  | none => trivial
  | some count => exact admitted count width

/-- A stored value evaluates to a cell with the alignment of its type. -/
theorem evalAligned_stored (ctx : EvalContext) (env : EvalEnv) {ty : Ty}
    (expression : Impact.Scalar) (value : Nat)
    (fits : (⟨storedAlignment ty, scalar value⟩ : Cell).Fits)
    (evaluated : expression.eval ctx env = .ok value) :
    evalAligned ctx env (Impact.storedAligned ty expression) =
      .ok ⟨storedAlignment ty, scalar value⟩ := by
  unfold Impact.storedAligned
  unfold storedAlignment at fits ⊢
  cases width : ty.storedWidth with
  | none => simp [evalAligned, evaluated, field, Except.map, Functor.map]
  | some count =>
    rw [width] at fits
    simp [evalAligned, sized, fits, evaluated, bind, Except.bind, pure, Except.pure]

/-- A stored value whose expression fails does not evaluate. -/
theorem evalAligned_stored_error (ctx : EvalContext) (env : EvalEnv) (ty : Ty)
    {expression : Impact.Scalar} {message : String}
    (failed : expression.eval ctx env = .error message) :
    ∃ reason, evalAligned ctx env (Impact.storedAligned ty expression) = .error reason := by
  unfold Impact.storedAligned
  cases ty.storedWidth with
  | none => exact ⟨message, by simp [evalAligned, failed, Except.map, Functor.map]⟩
  | some width => exact ⟨message, by simp [evalAligned, failed, bind, Except.bind]⟩

theorem evalOp_supported (ctx : EvalContext) (env : EvalEnv)
    (operation : Impact.Op) (native : Op)
    (accepted : evalOp ctx env operation = .ok native) :
    ScalarOperation operation := by
  cases operation with
  | dup | index _ _ | member | insert _ => simp [ScalarOperation]
  | mapIndex _ aligned | push aligned _ | popeq aligned =>
    cases evaluated : evalAligned ctx env aligned with
    | error message => simp [evalOp, evaluated, Except.map, Functor.map] at accepted
    | ok cell => exact evalAligned_supported ctx env aligned cell evaluated
  | _ => simp_all [evalOp]

private theorem evalOperations_each {ctx : EvalContext} {env : EvalEnv}
    {operations : List Impact.Op} {native : List Op}
    (accepted : operations.mapM (evalOp ctx env) = .ok native) :
    ∀ operation ∈ operations, ∃ value, evalOp ctx env operation = .ok value := by
  induction operations generalizing native with
  | nil => simp
  | cons operation rest ih =>
    simp only [List.mapM_cons] at accepted
    cases head : evalOp ctx env operation with
    | error message => simp [head, bind, Except.bind] at accepted
    | ok value =>
      cases tail : rest.mapM (evalOp ctx env) with
      | error message => simp [head, tail, bind, Except.bind] at accepted
      | ok values => simpa [head] using ih tail

theorem evalOperations_supported (ctx : EvalContext) (env : EvalEnv)
    (operations : List Impact.Op) (native : List Op)
    (accepted : operations.mapM (evalOp ctx env) = .ok native) :
    ∀ operation ∈ operations, ScalarOperation operation := by
  intro operation member
  obtain ⟨value, evaluated⟩ := evalOperations_each accepted operation member
  exact evalOp_supported ctx env operation value evaluated

example (ctx : EvalContext) (env : EvalEnv) :
    evalOp ctx env .dup = .ok .dup := rfl

example (ctx : EvalContext) (env : EvalEnv) :
    evalOp ctx env .newMap =
      .error "unsupported Impact operation in scalar state interpreter" := rfl

def evalFields (ctx : EvalContext) (env : EvalEnv)
    (fields : List Impact.Scalar) : Except String (List Scalar) :=
  fields.mapM fun expression => scalar <$> expression.eval ctx env

private theorem evalFields_suffix (ctx : EvalContext) (env : EvalEnv)
    (before after : List Impact.Scalar) (values : List Scalar)
    (accepted : evalFields ctx env (before ++ after) = .ok values) :
    ∃ suffixValues, evalFields ctx env after = .ok suffixValues := by
  simp only [evalFields, List.mapM_append] at accepted
  cases head : before.mapM (fun expression => scalar <$> expression.eval ctx env) with
  | error message => simp [head, bind, Except.bind] at accepted
  | ok headValues =>
    cases suffix : after.mapM (fun expression => scalar <$> expression.eval ctx env) with
    | error message => simp [head, suffix, bind, Except.bind] at accepted
    | ok suffixValues => exact ⟨suffixValues, suffix⟩

private theorem evalFields_single (ctx : EvalContext) (env : EvalEnv)
    (expression : Impact.Scalar) (values : List Scalar)
    (accepted : evalFields ctx env [expression] = .ok values) :
    ∃ value, expression.eval ctx env = .ok value := by
  simp only [evalFields, List.mapM_cons, List.mapM_nil] at accepted
  cases evaluated : expression.eval ctx env with
  | error message => simp [evaluated, bind, Except.bind, Except.map, Functor.map] at accepted
  | ok value => exact ⟨value, rfl⟩

private theorem evalFields_single_exact (ctx : EvalContext) (env : EvalEnv)
    (expression : Impact.Scalar) :
    evalFields ctx env [expression] = (fun value => [scalar value]) <$> expression.eval ctx env := by
  cases evaluated : expression.eval ctx env with
  | error message =>
    simp [evalFields, List.mapM_cons, evaluated, bind,
      Except.bind, Except.map, Functor.map] <;> rfl
  | ok value =>
    simp [evalFields, List.mapM_cons, List.mapM_nil, evaluated, bind,
      Except.bind, Except.map, Functor.map] <;> rfl

/-- Whether the value of an operand fits the bytes that its alignment names. An
operand that fails to evaluate has no value. -/
def OperandFits (ctx : EvalContext) (env : EvalEnv) : Impact.Aligned → Prop
  | .sized width expression =>
      ∀ value, expression.eval ctx env = .ok value → (sized width (scalar value)).Fits
  | _ => True

def OperationFits (ctx : EvalContext) (env : EvalEnv) : Impact.Op → Prop
  | .mapIndex _ value | .push value _ | .popeq value => OperandFits ctx env value
  | _ => True

/-- Every value of the operands fits, whatever the environment holds. -/
def Bounded (operation : Impact.Op) : Prop :=
  ∀ ctx env, ctx.modulus = Field.modulus → OperationFits ctx env operation

private theorem evalAligned_operandFits {ctx : EvalContext} {env : EvalEnv}
    {aligned : Impact.Aligned} {held : Cell} (accepted : evalAligned ctx env aligned = .ok held) :
    OperandFits ctx env aligned := by
  cases aligned with
  | sized width expression =>
    intro value evaluated
    by_cases fits : (sized width (scalar value)).Fits
    · exact fits
    · simp [evalAligned, evaluated, bind, Except.bind, fits, throw, throwThe,
        MonadExceptOf.throw] at accepted
  | _ => trivial

theorem evalOp_operationFits {ctx : EvalContext} {env : EvalEnv} {operation : Impact.Op}
    {native : Op} (accepted : evalOp ctx env operation = .ok native) :
    OperationFits ctx env operation := by
  cases operation with
  | mapIndex _ aligned | push aligned _ | popeq aligned =>
    cases evaluated : evalAligned ctx env aligned with
    | error message => simp [evalOp, evaluated, Except.map, Functor.map] at accepted
    | ok held => exact evalAligned_operandFits evaluated
  | _ => trivial

theorem evalPlan_operationFits {ctx : EvalContext} {env : EvalEnv} {plan : Impact.Plan}
    {native : List Op} (evaluated : evalPlan ctx env plan = .ok native) :
    ∀ operation ∈ plan.operations, OperationFits ctx env operation := fun operation member =>
  let ⟨_, accepted⟩ := evalOperations_each evaluated operation member
  evalOp_operationFits accepted

theorem evalOperations_chunks (ctx : EvalContext) (env : EvalEnv)
    (chunks : List (List Impact.Op)) (native : List Op)
    (accepted : chunks.flatten.mapM (evalOp ctx env) = .ok native) :
    ∃ groups, chunks.mapM (fun chunk => chunk.mapM (evalOp ctx env)) = .ok groups ∧
      native = groups.flatten := by
  induction chunks generalizing native with
  | nil =>
    simp at accepted
    cases accepted
    exact ⟨[], rfl, rfl⟩
  | cons chunk rest ih =>
    simp only [List.flatten_cons, List.mapM_append] at accepted
    cases head : chunk.mapM (evalOp ctx env) with
    | error message => simp [head, bind, Except.bind] at accepted
    | ok first =>
      cases tail : rest.flatten.mapM (evalOp ctx env) with
      | error message => simp [head, tail, bind, Except.bind] at accepted
      | ok remaining =>
        simp [head, tail, bind, Except.bind] at accepted
        cases accepted
        obtain ⟨groups, groupEval, groupFlat⟩ := ih remaining tail
        refine ⟨first :: groups, ?_, ?_⟩
        · simp only [List.mapM_cons, head, groupEval]
          rfl
        · simp [groupFlat]

def FieldAdmitted : Impact.Op → Prop
  | .index slot _ => slot < Field.modulus
  | .mapIndex slot _ => slot < Field.modulus
  | .insert levels => levels < 16
  | _ => True

private theorem literal_eval (ctx : EvalContext) (env : EvalEnv)
    (n : Nat) (modulus : ctx.modulus = Field.modulus)
    (bound : n < Field.modulus) :
    (Expr.native n : Expr .native).eval ctx env = .ok n := by
  simp [Expr.eval, modulus, bound] <;> rfl

private theorem evalFields_literal_cons (ctx : EvalContext) (env : EvalEnv)
    (n : Nat) (rest : List Impact.Scalar)
    (modulus : ctx.modulus = Field.modulus)
    (bound : n < Field.modulus) :
    evalFields ctx env ((.native n) :: rest) =
      (fun values => scalar n :: values) <$> evalFields ctx env rest := by
  simp [evalFields, List.mapM_cons, literal_eval ctx env n modulus bound, Except.map, Functor.map] <;> rfl

private theorem evalFields_slotKey (ctx : EvalContext) (env : EvalEnv) (slot : Nat)
    (modulus : ctx.modulus = Field.modulus) (bound : slot < Field.modulus) :
    evalFields ctx env (Impact.slotKey slot).fields = .ok (NativeState.slotKey slot).fields := by
  change evalFields ctx env [.native 1, .native 1, .native slot] = _
  rw [evalFields_literal_cons ctx env 1 _ modulus (by decide),
    evalFields_literal_cons ctx env 1 _ modulus (by decide),
    evalFields_literal_cons ctx env slot _ modulus bound]
  rfl

/-- The pushed key of a root field is the byte that indexes the root. -/
theorem evalAligned_slotKey (ctx : EvalContext) (env : EvalEnv) (slot : Nat)
    (modulus : ctx.modulus = Field.modulus) (small : slot < 256) :
    evalAligned ctx env (Impact.slotKey slot) = .ok (NativeState.slotKey slot) := by
  have bound : slot < Field.modulus := Nat.lt_trans small (by decide)
  have held : (sized 1 (scalar slot)).Fits := by
    refine ⟨by decide, by decide, ?_⟩
    change (scalar slot).val < 256 ^ 1
    rwa [scalar_no_wrap slot bound]
  simp [evalAligned, literal_eval ctx env slot modulus bound, held, NativeState.slotKey,
    bind, Except.bind, pure, Except.pure]

/-- Field encoding preserves both successful aligned values and expression
errors, for a value that fits its byte width. This exact form is used when
operation evaluation is compared with its scalar field encoding. -/
theorem evalAligned_fields_exact (ctx : EvalContext) (env : EvalEnv)
    (value : Impact.Aligned) (supported : ScalarAligned value)
    (fits : OperandFits ctx env value) (modulus : ctx.modulus = Field.modulus) :
    evalFields ctx env value.fields = (evalAligned ctx env value).map Cell.fields := by
  cases value with
  | field expression =>
    have oneBound : 1 < Field.modulus := by decide
    have alignmentBound : Field.modulus - 2 < Field.modulus := by decide
    change evalFields ctx env
      [.native 1, .native (Field.modulus - 2), expression] =
        (evalAligned ctx env (.field expression)).map Cell.fields
    rw [evalFields_literal_cons ctx env 1 _ modulus oneBound]
    rw [evalFields_literal_cons ctx env (Field.modulus - 2) _ modulus alignmentBound]
    rw [evalFields_single_exact]
    cases evaluated : expression.eval ctx env with
    | error message =>
      simp [evalAligned, evaluated,
        bind, Except.bind, Except.map, Functor.map] <;> rfl
    | ok number =>
      simp [evalAligned, evaluated, Cell.fields, Alignment.scalar, field, scalar_one_eq,
        bind, Except.bind, Except.map, Functor.map] <;> rfl
  | bit value =>
    have oneBound : 1 < Field.modulus := by decide
    change evalFields ctx env
      [.native 1, .native 1, .native (if value then 1 else 0)] =
        (evalAligned ctx env (.bit value)).map Cell.fields
    rw [evalFields_literal_cons ctx env 1 _ modulus oneBound]
    rw [evalFields_literal_cons ctx env 1 _ modulus oneBound]
    cases value with
    | false =>
      have valueBound : (if false then 1 else 0) < Field.modulus := by decide
      rw [evalFields_literal_cons ctx env (if false then 1 else 0) _ modulus valueBound]
      simp [evalFields, evalAligned, Cell.fields, Alignment.scalar, boolean, sized, bit,
        scalar_one_eq,
        one, zero, Except.map, Functor.map] <;> rfl
    | true =>
      have valueBound : (if true then 1 else 0) < Field.modulus := by decide
      rw [evalFields_literal_cons ctx env (if true then 1 else 0) _ modulus valueBound]
      simp [evalFields, evalAligned, Cell.fields, Alignment.scalar, boolean, sized, bit,
        scalar_one_eq,
        one, Except.map, Functor.map] <;> rfl
  | bitExpr expression =>
    have oneBound : 1 < Field.modulus := by decide
    have oneEval : (Expr.native 1 : Expr .native).eval ctx env = .ok 1 := by
      simp [Expr.eval, modulus, Field.modulus] <;> rfl
    have zeroEval : (Expr.native 0 : Expr .native).eval ctx env = .ok 0 := by
      simp [Expr.eval, modulus, Field.modulus] <;> rfl
    change evalFields ctx env
      [.native 1, .native 1, .select expression (.native 1) (.native 0)] =
        (evalAligned ctx env (.bitExpr expression)).map Cell.fields
    rw [evalFields_literal_cons ctx env 1 _ modulus oneBound]
    rw [evalFields_literal_cons ctx env 1 _ modulus oneBound]
    rw [evalFields_single_exact]
    cases evaluated : expression.eval ctx env with
    | error message =>
      simp [evalAligned, Expr.eval, evaluated,
        scalar_one_eq, one, Except.map,
        oneEval, zeroEval, Field.modulus, Functor.map] <;> rfl
    | ok bitValue =>
      cases bitValue <;>
        simp [evalAligned, Expr.eval, evaluated, Cell.fields, Alignment.scalar, boolean, sized, bit,
          scalar_one_eq, one, zero, Except.map,
          oneEval, zeroEval, Field.modulus, Functor.map] <;> rfl
  | sized width expression =>
    have bound : width < Field.modulus := Nat.lt_of_le_of_lt supported.2 (by decide)
    change evalFields ctx env [.native 1, .native width, expression] =
      (evalAligned ctx env (.sized width expression)).map Cell.fields
    rw [evalFields_literal_cons ctx env 1 _ modulus (by decide)]
    rw [evalFields_literal_cons ctx env width _ modulus bound]
    rw [evalFields_single_exact]
    cases evaluated : expression.eval ctx env with
    | error message =>
      simp [evalAligned, evaluated, bind, Except.bind, Except.map, Functor.map]
    | ok number =>
      have held := fits number evaluated
      simp [evalAligned, evaluated, held, bind, Except.bind, Except.map, Functor.map]
      rfl
  | foreignKey _ _ | bytes32 _ | bytes _ _ | compress _ | compressString _
    | nativeFields _ | counter _ => simp [ScalarAligned] at supported

theorem evalAligned_fields (ctx : EvalContext) (env : EvalEnv)
    (value : Impact.Aligned) (cell : Cell)
    (modulus : ctx.modulus = Field.modulus)
    (accepted : evalAligned ctx env value = .ok cell) :
    evalFields ctx env value.fields = .ok cell.fields := by
  have exact := evalAligned_fields_exact ctx env value
    (evalAligned_supported ctx env value cell accepted) (evalAligned_operandFits accepted) modulus
  rw [accepted] at exact
  simpa [Except.map] using exact

private theorem evalFields_append_exact (ctx : EvalContext) (env : EvalEnv)
    (before after : List Impact.Scalar) :
    evalFields ctx env (before ++ after) =
      (evalFields ctx env before).bind fun beforeValues =>
        (evalFields ctx env after).map fun suffix => beforeValues ++ suffix := by
  simp [evalFields, List.mapM_append, bind, Except.bind, Except.map,
    Functor.map] <;> rfl

/-- The operation field encoder has the same success values and exact failure
messages as the scalar operation interpreter on its supported, field-admitted
fragment. -/
theorem evalOp_fields_exact (ctx : EvalContext) (env : EvalEnv)
    (operation : Impact.Op) (supported : ScalarOperation operation)
    (fits : OperationFits ctx env operation) (modulus : ctx.modulus = Field.modulus)
    (admitted : FieldAdmitted operation) :
    evalFields ctx env operation.fields =
      (evalOp ctx env operation).map NativeState.Op.fields := by
  cases operation with
  | dup =>
    change evalFields ctx env [.native 0x30] =
      (evalOp ctx env .dup).map NativeState.Op.fields
    rw [evalFields_literal_cons ctx env 0x30 [] modulus (by decide)]
    rfl
  | member =>
    change evalFields ctx env [.native 0x18] =
      (evalOp ctx env .member).map NativeState.Op.fields
    rw [evalFields_literal_cons ctx env 0x18 [] modulus (by decide)]
    rfl
  | insert levels =>
    have fits : levels < 16 := admitted
    have bound : 0x90 + levels < Field.modulus :=
      Nat.lt_trans (Nat.add_lt_add_left fits 0x90) (by decide)
    simp only [Impact.Op.fields, Impact.Op.fieldGroups, Impact.operandGroup, dite_eq_left fits,
      List.flatten_singleton]
    change evalFields ctx env [.native (0x90 + levels)] =
      (evalOp ctx env (.insert levels)).map NativeState.Op.fields
    rw [evalFields_literal_cons ctx env (0x90 + levels) [] modulus bound]
    rfl
  | index slot path =>
    have slotBound : slot < Field.modulus := admitted
    have opcodeBound : (if path then 0x70 else 0x50) < Field.modulus := by
      cases path <;> decide
    change evalFields ctx env
      (.native (if path then 0x70 else 0x50) :: (Impact.slotKey slot).fields) =
      (evalOp ctx env (.index slot path)).map NativeState.Op.fields
    rw [evalFields_literal_cons ctx env _ _ modulus opcodeBound,
      evalFields_slotKey ctx env slot modulus slotBound]
    rfl
  | mapIndex slot key =>
    have slotBound : slot < Field.modulus := admitted
    have opcodeBound : 0x51 < Field.modulus := by decide
    have slotPrefix : evalFields ctx env
        ([.native 0x51] ++ (Impact.slotKey slot).fields) =
        .ok (scalar 0x51 :: (NativeState.slotKey slot).fields) := by
      change evalFields ctx env (.native 0x51 :: (Impact.slotKey slot).fields) = _
      rw [evalFields_literal_cons ctx env 0x51 _ modulus opcodeBound,
        evalFields_slotKey ctx env slot modulus slotBound]
      rfl
    have keyFields := evalAligned_fields_exact ctx env key supported fits modulus
    simp only [Impact.Op.fields, Impact.Op.fieldGroups, List.flatten_singleton]
    change evalFields ctx env
        (([.native 0x51] ++ (Impact.slotKey slot).fields) ++ key.fields) =
      (evalOp ctx env (.mapIndex slot key)).map NativeState.Op.fields
    rw [evalFields_append_exact, slotPrefix, keyFields]
    cases aligned : evalAligned ctx env key <;>
      simp [evalOp, aligned, NativeState.Op.fields,
        Except.map, Functor.map] <;> rfl
  | push value storage =>
    have alignedSupported : ScalarAligned value := by
      simpa [ScalarOperation] using supported
    have opcodeBound : (if storage then 0x11 else 0x10) < Field.modulus := by
      cases storage <;> decide
    have alignedFields := evalAligned_fields_exact ctx env value
      alignedSupported fits modulus
    simp only [Impact.Op.fields, Impact.Op.fieldGroups, List.flatten_singleton]
    change evalFields ctx env
      (.native (if storage then 0x11 else 0x10) :: .native 1 :: value.fields) =
        (evalOp ctx env (.push value storage)).map NativeState.Op.fields
    rw [evalFields_literal_cons ctx env _ _ modulus opcodeBound]
    rw [evalFields_literal_cons ctx env 1 _ modulus (by decide)]
    cases aligned : evalAligned ctx env value with
    | error message =>
      rw [alignedFields]
      simp [evalOp, aligned,
        Except.map, Functor.map]
    | ok cell =>
      rw [alignedFields]
      simp [evalOp, aligned, NativeState.Op.fields, scalar_one_eq,
        Except.map, Functor.map]
  | popeq value =>
    have alignedSupported : ScalarAligned value := by
      simpa [ScalarOperation] using supported
    have alignedFields := evalAligned_fields_exact ctx env value
      alignedSupported fits modulus
    simp only [Impact.Op.fields, Impact.Op.fieldGroups, List.flatten_singleton]
    change evalFields ctx env (.native 0x0c :: value.fields) =
      (evalOp ctx env (.popeq value)).map NativeState.Op.fields
    rw [evalFields_literal_cons ctx env 0x0c _ modulus (by decide)]
    cases aligned : evalAligned ctx env value with
    | error message =>
      rw [alignedFields]
      simp [evalOp, aligned, Except.map, Functor.map]
    | ok cell =>
      rw [alignedFields]
      simp [evalOp, aligned, NativeState.Op.fields, Except.map, Functor.map]
  | _ => simp [ScalarOperation] at supported

/-- Successful operation interpretation is a direct corollary of the exact
correspondence. -/
theorem evalOp_fields (ctx : EvalContext) (env : EvalEnv)
    (operation : Impact.Op) (native : Op)
    (modulus : ctx.modulus = Field.modulus)
    (admitted : FieldAdmitted operation)
    (accepted : evalOp ctx env operation = .ok native) :
    evalFields ctx env operation.fields = .ok native.fields := by
  have supported := evalOp_supported ctx env operation native accepted
  have exact := evalOp_fields_exact ctx env operation supported (evalOp_operationFits accepted)
    modulus admitted
  rw [accepted] at exact
  simpa [Except.map] using exact

/-- The exact field-operation correspondence composes over ordered operation
lists, preserving group boundaries and the first evaluation error. -/
theorem evalOperations_fields_exact (ctx : EvalContext) (env : EvalEnv)
    (operations : List Impact.Op)
    (supported : ∀ operation ∈ operations, ScalarOperation operation)
    (fits : ∀ operation ∈ operations, OperationFits ctx env operation)
    (modulus : ctx.modulus = Field.modulus)
    (admitted : ∀ operation ∈ operations, FieldAdmitted operation) :
    operations.mapM (fun operation => evalFields ctx env operation.fields) =
      (operations.mapM (evalOp ctx env)).map (List.map NativeState.Op.fields) := by
  induction operations with
  | nil => rfl
  | cons operation rest ih =>
    have headSupported := supported operation (by simp)
    have tailSupported : ∀ item ∈ rest, ScalarOperation item := by
      intro item member
      exact supported item (by simp [member])
    have headAdmitted := admitted operation (by simp)
    have tailAdmitted : ∀ item ∈ rest, FieldAdmitted item := by
      intro item member
      exact admitted item (by simp [member])
    have head := evalOp_fields_exact ctx env operation headSupported (fits operation (by simp))
      modulus headAdmitted
    have tail := ih tailSupported (fun item member => fits item (by simp [member])) tailAdmitted
    cases headEval : evalOp ctx env operation <;>
      cases tailEval : rest.mapM (evalOp ctx env) <;>
        simp [List.mapM_cons, head, tail, headEval, tailEval, bind,
          Except.bind, Except.map] <;> rfl

/-- The interpreted Impact operation fields equal the native VM field groups
for every accepted operation, with no rearrangement or flattened boundaries. -/
theorem evalOperations_fields (ctx : EvalContext) (env : EvalEnv)
    (operations : List Impact.Op) (native : List Op)
    (modulus : ctx.modulus = Field.modulus)
    (admitted : ∀ operation ∈ operations, FieldAdmitted operation)
    (accepted : operations.mapM (evalOp ctx env) = .ok native) :
    operations.mapM (fun operation => evalFields ctx env operation.fields) =
      .ok (native.map Op.fields) := by
  have supported := evalOperations_supported ctx env operations native accepted
  have exact := evalOperations_fields_exact ctx env operations supported
    (evalPlan_operationFits (plan := {operations}) accepted) modulus admitted
  rw [accepted] at exact
  simpa [Except.map] using exact

/-- The native schedule preserves exact operation boundaries and order. -/
theorem evalPlan_operations (ctx : EvalContext) (env : EvalEnv)
    (operations : List Impact.Op) :
    evalPlan ctx env {operations := operations} =
      operations.mapM (evalOp ctx env) := rfl

/-- Successful interpretation of an actual Impact plan establishes the exact
scalar operation support needed to interpret its native schedule. -/
theorem evalPlan_supported (ctx : EvalContext) (env : EvalEnv)
    (plan : Impact.Plan) (ops : List Op)
    (evaluated : evalPlan ctx env plan = .ok ops) :
    ∀ operation ∈ plan.operations, ScalarOperation operation := by
  apply evalOperations_supported ctx env plan.operations ops
  simpa only [evalPlan] using evaluated

/-- A public input is pushed and popped as one Field. -/
theorem publicInputScalarOperation_shape {input : Input} {operation : Impact.Op}
    (member : operation ∈ Impact.publicInputScalarOperations input) :
    ∃ expression, operation = .push (.field expression) ∨
      operation = .popeq (.field expression) := by
  cases input with
  | mk name ty visibility span =>
    cases visibility <;> cases ty <;>
      simp only [Impact.publicInputScalarOperations, List.mem_cons, List.not_mem_nil, or_false]
        at member <;>
      exact ⟨_, member⟩

private theorem publicInputScalarOperation_supported (input : Input)
    (operation : Impact.Op)
    (member : operation ∈ Impact.publicInputScalarOperations input) :
    ScalarOperation operation := by
  obtain ⟨_, rfl | rfl⟩ := publicInputScalarOperation_shape member <;> trivial

private theorem publicInputScalarOperations_supported (inputs : List Input)
    (operation : Impact.Op)
    (member : operation ∈ inputs.flatMap Impact.publicInputScalarOperations) :
    ScalarOperation operation := by
  induction inputs with
  | nil => simp at member
  | cons input rest ih =>
    simp only [List.flatMap_cons, List.mem_append] at member
    rcases member with first | remaining
    · exact publicInputScalarOperation_supported input operation first
    · exact ih remaining

/-- A successful scalar-qualified source prefix preserves the scalar VM
operation boundary and leaves the prior plan's support obligations intact. -/
theorem publicInputPlan_scalar_supported (inputs : List Input)
    (initial plan : Impact.Plan)
    (accepted : Impact.publicInputPlan inputs initial = .ok plan)
    (compatible : ∀ input ∈ inputs, Impact.publicInputScalarCompatible input)
    (initialSupported : ∀ operation ∈ initial.operations, ScalarOperation operation) :
    ∀ operation ∈ plan.operations, ScalarOperation operation := by
  have ordered := Impact.publicInputPlan_scalar_operations inputs initial plan
    accepted compatible
  intro operation member
  rw [ordered] at member
  simp only [List.mem_append] at member
  rcases member with prior | publicMember
  · exact initialSupported operation prior
  · exact publicInputScalarOperations_supported inputs operation publicMember

end Noctium.Verification.GenericStateOps
