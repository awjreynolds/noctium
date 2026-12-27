import Noctium.Verification.GuardedRequireSemantics
import Noctium.Verification.GuardedScalarExpressionAdmission
import Noctium.Verification.GuardedScalarTotalization
import Noctium.Verification.GenericStateEffectValidation
import Noctium.Verification.GenericStateReadCellEvaluation

/-! What a guarded effect evaluates to when its guard is false. The compiler
still lowers the operands of a skipped effect, so witness construction needs
each totalized operand to evaluate even though the source never runs it. -/

namespace Noctium.Verification.ShippedGuardedSemantics

open Backend ScalarNormalization
open NativeRelation (HashAgreement Hash scalar)
open GenericStateEffectValidation (stateEffectCaps)

/-- Every listed name that `types` declares holds a canonical value of its
declared type. -/
def CoversNames (names : List String) (types : TypeEnv) (env : EvalEnv) : Prop :=
  ∀ name ∈ names, ∀ ty, types.lookup name = some ty → Nonempty (ScalarType ty) →
    ∃ value : ty.Denote, env.lookup name = some (Value.pack ty value) ∧ Canonical ty value

private theorem CoversNames.mono {small large : List String} {types : TypeEnv} {env : EvalEnv}
    (covers : CoversNames large types env) (included : ∀ name ∈ small, name ∈ large) :
    CoversNames small types env :=
  fun name inside => covers name (included name inside)

private theorem CoversNames.bind {names : List String} {types : TypeEnv} {env : EvalEnv}
    (covers : CoversNames names types env) (label : String) {source : Ty} {value : source.Denote}
    (canonical : Canonical source value) :
    CoversNames names ((label, source) :: types) ((label, Value.pack source value) :: env) := by
  intro name inside ty found scalarType
  rw [List.lookup_cons] at found ⊢
  split at found
  next same =>
    cases found
    exact ⟨value, rfl, canonical⟩
  next different =>
    exact covers name inside ty found scalarType

private theorem bind_unit {first : Except String Unit} {next : Unit → Except String Unit} :
    (first >>= next) = .ok () ↔ first = .ok () ∧ next () = .ok () := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem check_unit {failed : Prop} [Decidable failed] {message : String}
    {skipped : Unit → Except String Unit} {next : Except String Unit} :
    (if failed then (throw message : Except String Unit) >>= skipped else next) = .ok () ↔
      ¬failed ∧ next = .ok () := by
  split <;> simp_all [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]

private theorem ref_declared {ty : Ty} {name : String} {types : TypeEnv}
    (scalarType : ScalarType ty)
    (valid : (Expr.ref name : Expr ty).validate stateEffectCaps types = .ok ()) :
    types.lookup name = some ty := by
  have declared : (match types.lookup name with
      | none => .error s!"unknown reference '{name}'"
      | some found => if found == ty then pure () else .error s!"type mismatch for '{name}'") =
        (.ok () : Except String Unit) := by
    cases scalarType <;> (simp only [Expr.validate, bind_unit] at valid; exact valid.2)
  cases found : types.lookup name with
  | none => simp [found] at declared
  | some actual =>
    simp only [found] at declared
    split at declared
    next same =>
      cases scalarType <;> cases actual <;> simp_all [BEq.beq, instBEqTy.beq]
    · contradiction

private theorem uint_bound {maximum : Nat}
    (valid : (Ty.uint maximum).validate stateEffectCaps = .ok ()) :
    maximum ≤ ScalarPolicy.maxUint := by
  simp only [Ty.validate, bind_unit] at valid
  have checked := valid.1
  simp only [Ty.scalarKind, ScalarPolicy.validate] at checked
  split at checked <;> simp_all

private theorem uint_field {maximum value : Nat} (typeBound : maximum ≤ ScalarPolicy.maxUint)
    (bound : value ≤ maximum) : value < Field.modulus :=
  Nat.lt_of_le_of_lt (Nat.le_trans bound typeBound) (by decide)

/-- The scalar result of a cast, a checked sum or a checked product exists
whenever the number fits the target. -/
private theorem uint_cast (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    {maximum number : Nat} (typeBound : maximum ≤ ScalarPolicy.maxUint)
    (bound : number ≤ maximum) :
    (if maximum ≤ ScalarPolicy.maxUint && number ≤ maximum && number < ctx.modulus
      then pure number
      else .error "scalar conversion exceeds unsigned bound" : Except String Nat) = .ok number := by
  simp [typeBound, bound, modulus, uint_field typeBound bound, Pure.pure, Except.pure]

private theorem select_false (ctx : EvalContext) (env : EvalEnv) (guard : Expr .bool)
    {ty : Ty} (yes no : Expr ty) {first second : ty.Denote}
    (inactive : guard.eval ctx env = .ok false) (left : yes.eval ctx env = .ok first)
    (right : no.eval ctx env = .ok second) :
    (Expr.select guard yes no).eval ctx env = .ok second := by
  simp [Expr.eval, inactive, left, right, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem uint_zero (ctx : EvalContext) (env : EvalEnv)
    (modulus : ctx.modulus = Field.modulus) {maximum : Nat}
    (typeBound : maximum ≤ ScalarPolicy.maxUint) :
    (Expr.uint maximum 0).eval ctx env = .ok 0 := by
  simp [Expr.eval, canonical_eq, typeBound, modulus, Field.modulus, Pure.pure, Except.pure]

private theorem cast_inactive (ctx : EvalContext) (env : EvalEnv)
    (modulus : ctx.modulus = Field.modulus) (guard : Expr .bool) {source target : Ty}
    (value : Expr source) (sourceType : ScalarType source) (targetType : ScalarType target)
    (inactive : guard.eval ctx env = .ok false) {result : source.Denote}
    (evaluated : (GuardedExpression.totalize guard value).eval ctx env = .ok result)
    (canonical : Canonical source result)
    (targetValid : target.validate stateEffectCaps = .ok ()) :
    ∃ value', (GuardedExpression.totalize guard (.cast target value)).eval ctx env =
      .ok value' := by
  have zeroNative : (Expr.native 0).eval ctx env = .ok 0 := by
    simp [Expr.eval, modulus, Field.modulus, Pure.pure, Except.pure]
  cases targetType with
  | native =>
    have bound := scalar_number_canonical sourceType result canonical
    cases sourceType <;> exact ⟨_, by
      rw [GuardedExpression.totalize]
      change (Expr.cast .native (GuardedExpression.totalize guard value)).eval ctx env = _
      simp only [Expr.eval, evaluated, Bind.bind, Except.bind]
      exact ite_eq_left (modulus ▸ bound)⟩
  | bool =>
    cases sourceType <;> exact ⟨_, by
      rw [GuardedExpression.totalize]
      change (Expr.cast .bool (GuardedExpression.totalize guard value)).eval ctx env = _
      simp only [Expr.eval, evaluated, Bind.bind, Except.bind]
      rfl⟩
  | uint maximum =>
    have typeBound := uint_bound targetValid
    cases sourceType with
    | native => exact ⟨0, by
        rw [GuardedExpression.totalize]
        change (Expr.cast (.uint maximum) (.select guard (GuardedExpression.totalize guard value)
          (.native 0))).eval ctx env = _
        rw [Expr.eval, select_false ctx env guard _ _ inactive evaluated zeroNative]
        exact uint_cast ctx modulus typeBound (Nat.zero_le _)⟩
    | bool =>
      by_cases small : maximum < 1
      · exact ⟨0, by
          rw [GuardedExpression.totalize]
          change (if decide (maximum < 1) = true
            then Expr.cast (.uint maximum) (.select guard (GuardedExpression.totalize guard value)
              (.bool false))
            else Expr.cast (.uint maximum) (GuardedExpression.totalize guard value)).eval ctx env =
              _
          rw [ite_eq_left (decide_eq_true small), Expr.eval,
            select_false (second := false) ctx env guard _ (.bool false) inactive evaluated
              (by simp [Expr.eval])]
          exact uint_cast ctx modulus typeBound (Nat.zero_le _)⟩
      · exact ⟨if result then 1 else 0, by
          rw [GuardedExpression.totalize]
          change (if decide (maximum < 1) = true
            then Expr.cast (.uint maximum) (.select guard (GuardedExpression.totalize guard value)
              (.bool false))
            else Expr.cast (.uint maximum) (GuardedExpression.totalize guard value)).eval ctx env =
              _
          rw [ite_eq_right (by simpa using small), Expr.eval, evaluated]
          exact uint_cast ctx modulus typeBound (by split <;> omega)⟩
    | uint sourceMaximum =>
      by_cases large : sourceMaximum > maximum
      · exact ⟨0, by
          rw [GuardedExpression.totalize]
          change (if decide (sourceMaximum > maximum) = true
            then Expr.cast (.uint maximum) (.select guard (GuardedExpression.totalize guard value)
              (.uint sourceMaximum 0))
            else Expr.cast (.uint maximum) (GuardedExpression.totalize guard value)).eval ctx env =
              _
          rw [ite_eq_left (decide_eq_true large), Expr.eval,
            select_false ctx env guard _ _ inactive evaluated
              (uint_zero ctx env modulus canonical.2.1)]
          exact uint_cast ctx modulus typeBound (Nat.zero_le _)⟩
      · exact ⟨result, by
          rw [GuardedExpression.totalize]
          change (if decide (sourceMaximum > maximum) = true
            then Expr.cast (.uint maximum) (.select guard (GuardedExpression.totalize guard value)
              (.uint sourceMaximum 0))
            else Expr.cast (.uint maximum) (GuardedExpression.totalize guard value)).eval ctx env =
              _
          rw [ite_eq_right (by simpa using large), Expr.eval, evaluated]
          exact uint_cast ctx modulus typeBound
            (Nat.le_trans canonical.2.2 (Nat.le_of_not_lt large))⟩

/-- A totalized scalar expression evaluates when its guard is false, even if
the source expression would fail there. The premises are that the source
expression validates, that the names it uses hold canonical values, and that
the guard reference is not captured by a source binder. -/
theorem eval_totalize_inactive {ty : Ty} {expression : Expr ty}
    (admitted : ScalarExpression expression) (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) (guardName : String) :
    ∀ (types : TypeEnv) (env : EvalEnv),
      guardName ∉ Impact.expressionNames expression →
      (Expr.ref guardName : Expr .bool).eval ctx env = .ok false →
      CoversNames (Impact.expressionNames expression) types env →
      expression.validate stateEffectCaps types = .ok () →
      ∃ value, (GuardedExpression.totalize (.ref guardName) expression).eval ctx env =
        .ok value := by
  have modulus := implementation.modulus
  have native : stateEffectCaps.nativeArithmetic = true := rfl
  have support {ty : Ty} {expression : Expr ty} (admitted : ScalarExpression expression) :=
    GuardedScalarExpressionAdmission.totalize_scalarExpression (.ref guardName)
      (ScalarExpression.ref guardName .bool) expression admitted
  have canonical {ty : Ty} {expression : Expr ty} (admitted : ScalarExpression expression)
      {env : EvalEnv} {value : ty.Denote}
      (evaluated : (GuardedExpression.totalize (.ref guardName) expression).eval ctx env =
        .ok value) : Canonical ty value :=
    GenericStateEvaluationCanonical.expression_eval_canonical ctx env _ (support admitted) value
      modulus evaluated
  induction admitted with
  | native value =>
    intro types env _ _ _ valid
    simp only [Expr.validate] at valid
    split at valid
    next bound =>
      exact ⟨value, by
        simp only [GuardedExpression.totalize, Expr.eval, modulus]
        rw [ite_eq_left (by simpa [stateEffectCaps] using bound)]; rfl⟩
    · contradiction
  | bool value => intro _ _ _ _ _ _; exact ⟨value, by simp [GuardedExpression.totalize, Expr.eval]⟩
  | uint maximum value =>
    intro types env _ _ _ valid
    simp only [Expr.validate, bind_unit] at valid
    have typeBound := uint_bound valid.1
    have checked := valid.2
    split at checked
    next bound =>
      exact ⟨value, by
        simp [GuardedExpression.totalize, Expr.eval, canonical_eq, typeBound, bound, modulus,
          uint_field typeBound bound, Pure.pure, Except.pure]⟩
    · contradiction
  | @ref ty name scalarType =>
    intro types env _ _ covers valid
    obtain ⟨value, lookup, canonicalValue⟩ :=
      covers name (by simp [Impact.expressionNames]) ty (ref_declared scalarType valid) ⟨scalarType⟩
    exact ⟨value, by
      rw [GuardedExpression.totalize]
      exact GenericStateReadCellEvaluation.canonical_ref_eval ctx env name ty value lookup modulus
        canonicalValue⟩
  | add left right _ _ leftIH rightIH | mul left right _ _ leftIH rightIH
  | sub left right _ _ leftIH rightIH =>
    intro types env fresh inactive covers valid
    simp only [Impact.expressionNames, List.mem_append, not_or] at fresh covers
    simp only [Expr.validate, native, Bool.not_true, Bool.false_eq_true, ite_false,
      bind_unit] at valid
    obtain ⟨first, leftEval⟩ := leftIH types env fresh.1 inactive
      (covers.mono fun _ => List.mem_append_left _) valid.1
    obtain ⟨second, rightEval⟩ := rightIH types env fresh.2 inactive
      (covers.mono fun _ => List.mem_append_right _) valid.2
    exact ⟨_, by
      simp only [GuardedExpression.totalize, Expr.eval, leftEval, rightEval, modulus]
      rfl⟩
  | uadd left right leftScalar rightScalar leftIH rightIH
  | umul left right leftScalar rightScalar leftIH rightIH =>
    intro types env fresh inactive covers valid
    simp only [Impact.expressionNames, List.mem_append, not_or] at fresh covers
    simp only [Expr.validate, native, Bool.not_true, Bool.false_eq_true, ite_false,
      bind_unit] at valid
    obtain ⟨first, leftEval⟩ := leftIH types env fresh.1 inactive
      (covers.mono fun _ => List.mem_append_left _) valid.2.1
    obtain ⟨second, rightEval⟩ := rightIH types env fresh.2 inactive
      (covers.mono fun _ => List.mem_append_right _) valid.2.2
    have leftBound := (canonical leftScalar leftEval).2.2
    have rightBound := (canonical rightScalar rightEval).2.2
    have typeBound := uint_bound valid.1
    first
    | exact ⟨_, by
        simp only [GuardedExpression.totalize, Expr.eval, leftEval, rightEval]
        exact uint_cast ctx modulus typeBound (Nat.add_le_add leftBound rightBound)⟩
    | exact ⟨_, by
        simp only [GuardedExpression.totalize, Expr.eval, leftEval, rightEval]
        exact uint_cast ctx modulus typeBound (Nat.mul_le_mul leftBound rightBound)⟩
  | @usub m n left right leftScalar rightScalar leftIH rightIH =>
    intro types env fresh inactive covers valid
    simp only [Impact.expressionNames, List.mem_append, not_or] at fresh covers
    simp only [Expr.validate, native, Bool.not_true, Bool.false_eq_true, ite_false,
      bind_unit] at valid
    obtain ⟨first, leftEval⟩ := leftIH types env fresh.1 inactive
      (covers.mono fun _ => List.mem_append_left _) valid.2.1
    obtain ⟨second, rightEval⟩ := rightIH types env fresh.2 inactive
      (covers.mono fun _ => List.mem_append_right _) valid.2.2
    have leftBound := (canonical leftScalar leftEval).2.1
    have rightBound := (canonical rightScalar rightEval).2.1
    exact ⟨0, by
      rw [GuardedExpression.totalize, Expr.eval]
      rw [select_false ctx env _ _ _ inactive leftEval (uint_zero ctx env modulus leftBound),
        select_false ctx env _ _ _ inactive rightEval (uint_zero ctx env modulus rightBound)]
      exact uint_cast ctx modulus leftBound (Nat.zero_le _)⟩
  | letE name value body sourceScalar valueScalar _ valueIH bodyIH =>
    intro types env fresh inactive covers valid
    simp only [Impact.expressionNames, List.mem_cons, List.mem_append, not_or] at fresh covers
    simp only [Expr.validate, bind_unit] at valid
    obtain ⟨bound, valueEval⟩ := valueIH types env fresh.2.1 inactive
      (covers.mono fun _ inside => List.mem_cons_of_mem _ (List.mem_append_left _ inside)) valid.1
    obtain ⟨result, bodyEval⟩ := bodyIH _ ((name, Value.pack _ bound) :: env) fresh.2.2
      ((GuardedScalarExpressionScope.eval_fresh_cons ctx _ (.ref guardName .bool) env name _
        (by simpa [Impact.expressionNames] using Ne.symm fresh.1)).trans inactive)
      ((covers.mono fun _ inside =>
        List.mem_cons_of_mem _ (List.mem_append_right _ inside)).bind name
          (canonical valueScalar valueEval)) valid.2
    exact ⟨result, by
      simp only [GuardedExpression.totalize, Expr.eval, valueEval]
      exact bodyEval⟩
  | assertE condition body _ _ conditionIH bodyIH =>
    intro types env fresh inactive covers valid
    simp only [Impact.expressionNames, List.mem_append, not_or] at fresh covers
    simp only [Expr.validate, bind_unit] at valid
    obtain ⟨_, conditionEval⟩ := conditionIH types env fresh.1 inactive
      (covers.mono fun _ => List.mem_append_left _) valid.1
    obtain ⟨result, bodyEval⟩ := bodyIH types env fresh.2 inactive
      (covers.mono fun _ => List.mem_append_right _) valid.2
    exact ⟨result, by
      rw [GuardedExpression.totalize, Expr.eval,
        select_false (second := true) ctx env _ _ (.bool true) inactive conditionEval
          (by simp [Expr.eval])]
      exact bodyEval⟩
  | copyValue value _ valueIH | disclose _ value _ valueIH =>
    intro types env fresh inactive covers valid
    simp only [Impact.expressionNames] at fresh covers
    simp only [Expr.validate] at valid
    obtain ⟨result, evaluated⟩ := valueIH types env fresh inactive covers valid
    exact ⟨result, by simpa only [GuardedExpression.totalize, Expr.eval] using evaluated⟩
  | ult left right _ _ leftIH rightIH =>
    intro types env fresh inactive covers valid
    simp only [Impact.expressionNames, List.mem_append, not_or] at fresh covers
    simp only [Expr.validate, native, Bool.not_true, Bool.false_eq_true, ite_false,
      bind_unit] at valid
    obtain ⟨first, leftEval⟩ := leftIH types env fresh.1 inactive
      (covers.mono fun _ => List.mem_append_left _) valid.2.1
    obtain ⟨second, rightEval⟩ := rightIH types env fresh.2 inactive
      (covers.mono fun _ => List.mem_append_right _) valid.2.2
    exact ⟨_, by
      simp only [GuardedExpression.totalize, Expr.eval, leftEval, rightEval]
      rfl⟩
  | eq left right scalarType _ _ leftIH rightIH =>
    intro types env fresh inactive covers valid
    simp only [Impact.expressionNames, List.mem_append, not_or] at fresh covers
    simp only [Expr.validate, check_unit, bind_unit] at valid
    obtain ⟨first, leftEval⟩ := leftIH types env fresh.1 inactive
      (covers.mono fun _ => List.mem_append_left _) valid.2.2.1
    obtain ⟨second, rightEval⟩ := rightIH types env fresh.2 inactive
      (covers.mono fun _ => List.mem_append_right _) valid.2.2.2
    exact ⟨_, by
      simp only [GuardedExpression.totalize, Expr.eval, leftEval, rightEval]
      rfl⟩
  | select condition yes no scalarType _ _ _ conditionIH yesIH noIH =>
    intro types env fresh inactive covers valid
    simp only [Impact.expressionNames, List.mem_append, not_or] at fresh covers
    simp only [Expr.validate, check_unit, bind_unit] at valid
    obtain ⟨_, conditionEval⟩ := conditionIH types env fresh.1.1 inactive
      (covers.mono fun _ inside => List.mem_append_left _ (List.mem_append_left _ inside))
      valid.2.2.2.1
    obtain ⟨_, yesEval⟩ := yesIH types env fresh.1.2 inactive
      (covers.mono fun _ inside => List.mem_append_left _ (List.mem_append_right _ inside))
      valid.2.2.2.2.1
    obtain ⟨_, noEval⟩ := noIH types env fresh.2 inactive
      (covers.mono fun _ => List.mem_append_right _) valid.2.2.2.2.2
    exact ⟨_, by
      simp only [GuardedExpression.totalize, Expr.eval, conditionEval, yesEval, noEval]
      rfl⟩
  | poseidon2 domain left right leftScalar rightScalar leftIH rightIH =>
    intro types env fresh inactive covers valid
    simp only [Impact.expressionNames, List.mem_append, not_or] at fresh covers
    simp only [Expr.validate, check_unit, bind_unit] at valid
    obtain ⟨first, leftEval⟩ := leftIH types env fresh.1 inactive
      (covers.mono fun _ => List.mem_append_left _) valid.2.2.1
    obtain ⟨second, rightEval⟩ := rightIH types env fresh.2 inactive
      (covers.mono fun _ => List.mem_append_right _) valid.2.2.2
    have domainBound : domain < Field.modulus := Nat.lt_of_not_le valid.1
    have leftBound : first < Field.modulus := (canonical leftScalar leftEval).1
    have rightBound : second < Field.modulus := (canonical rightScalar rightEval).1
    have called := implementation.calls ⟨domain, domainBound⟩ ⟨first, leftBound⟩
      ⟨second, rightBound⟩
    dsimp only at called
    exact ⟨_, by
      simp only [GuardedExpression.totalize, Expr.eval, leftEval, rightEval, modulus,
        ite_eq_right (Nat.not_le.mpr domainBound), called, Bind.bind, Except.bind,
        ite_eq_right (Nat.not_le.mpr (Fin.isLt _))]
      rfl⟩
  | cast value sourceType targetType valueScalar valueIH =>
    intro types env fresh inactive covers valid
    simp only [Impact.expressionNames] at fresh covers
    simp only [Expr.validate, check_unit, bind_unit] at valid
    obtain ⟨result, evaluated⟩ := valueIH types env fresh inactive covers valid.2.2.2
    have canonicalValue := canonical valueScalar evaluated
    exact cast_inactive ctx env modulus (.ref guardName) value sourceType targetType inactive
      evaluated canonicalValue valid.2.2.1

/-- Every name that `types` declares holds a canonical value of its type. -/
def Covers (types : TypeEnv) (env : EvalEnv) : Prop :=
  ∀ names, CoversNames names types env

/-- A fresh guard binder leaves the names of an expression covered. -/
private theorem CoversNames.shadow {names : List String} {types : TypeEnv} {env : EvalEnv}
    (covers : CoversNames names types env) {binder : String} (value : Value)
    (fresh : binder ∉ names) : CoversNames names types ((binder, value) :: env) := by
  intro name inside ty found scalarType
  have different : (name == binder) = false :=
    beq_eq_false_iff_ne.mpr fun same => fresh (same ▸ inside)
  simpa only [List.lookup_cons, different] using covers name inside ty found scalarType

private theorem captured_false (ctx : EvalContext) (env : EvalEnv) (binder : String) :
    (Expr.ref binder : Expr .bool).eval ctx ((binder, Value.pack .bool false) :: env) =
      .ok false := by
  simp [Expr.eval, Value.pack, Value.as, canonical_eq, Pure.pure, Except.pure]

private theorem inactive_operand {ty : Ty} {expression : Expr ty}
    (admitted : ScalarExpression expression) (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) {types : TypeEnv} {env : EvalEnv}
    (covers : Covers types env)
    (valid : expression.validate stateEffectCaps types = .ok ())
    {binder : String} (fresh : binder ∉ Impact.expressionNames expression) :
    ∃ value, (GuardedExpression.totalize (.ref binder) expression).eval ctx
      ((binder, Value.pack .bool false) :: env) = .ok value :=
  eval_totalize_inactive admitted ctx hash implementation binder types _ fresh
    (captured_false ctx env binder) ((covers _).shadow _ fresh) valid

/-- The operand that the compiler stores for a guarded effect evaluates when
the guard is false. -/
theorem eval_skipped_operand {ty : Ty} {expression : Expr ty}
    (admitted : ScalarExpression expression) (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) {types : TypeEnv} {env : EvalEnv}
    (covers : Covers types env)
    (valid : expression.validate stateEffectCaps types = .ok ())
    {guard : Expr .bool} (inactive : guard.eval ctx env = .ok false)
    {binder : String} (fresh : binder ∉ Impact.expressionNames expression) :
    ∃ value, (Expr.letE binder guard
      (GuardedExpression.totalize (.ref binder) expression)).eval ctx env = .ok value := by
  obtain ⟨value, evaluated⟩ :=
    inactive_operand admitted ctx hash implementation covers valid fresh
  exact ⟨value, by simpa only [Expr.eval, inactive, Bind.bind, Except.bind] using evaluated⟩

/-- The assertion that the compiler emits for a guarded requirement holds
when the guard is false. -/
theorem eval_skipped_requirement {required : Expr .bool}
    (admitted : ScalarExpression required) (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) {types : TypeEnv} {env : EvalEnv}
    (covers : Covers types env)
    (valid : required.validate stateEffectCaps types = .ok ())
    {guard : Expr .bool} (inactive : guard.eval ctx env = .ok false) :
    (Impact.totalizeActivityCondition guard required).eval ctx env = .ok true := by
  obtain ⟨binder, shape, _, fresh⟩ := Impact.totalizeActivityCondition_shape guard required
  obtain ⟨_, evaluated⟩ := inactive_operand admitted ctx hash implementation covers valid fresh
  exact GuardedRequireSemantics.totalizeActivityCondition_inactive_eval ctx env guard required
    binder shape inactive evaluated

end Noctium.Verification.ShippedGuardedSemantics
