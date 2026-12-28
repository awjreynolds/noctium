import proofs.EffectCallGather
import Noctium.Verification.GuardedScalarTotalization

/-! The operands of a conditional effect. The compiler replaces each scalar operand by a copy
that cannot fail while the condition is false. `gateAll` builds the same copies. They evaluate as
the originals when the condition holds, and `idle` collects the rows that accept when it does
not. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation Verification.ScalarNormalization
open OpenZeppelinPort.ConfidentialTokenNative
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)
open Backend.Impact (expressionNames)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step} {Γ : Symbols}
  {env : EvalEnv} {state : LedgerState}

/-! ### Operands that cannot fail -/

def scalarType : Ty → _root_.Bool
  | .native | .bool | .uint _ => Bool.true
  | _ => Bool.false

/-- The scalar expressions that the compiler guards. -/
def scalarExpr : {ty : Ty} → Expr ty → _root_.Bool
  | _, .native _ | _, .bool _ | _, .uint .. => Bool.true
  | ty, .ref _ => scalarType ty
  | _, .add a b | _, .mul a b | _, .sub a b | _, .uadd a b | _, .usub a b | _, .umul a b
  | _, .boolAnd a b | _, .boolOr a b | _, .boolXor a b | _, .ult a b => scalarExpr a && scalarExpr b
  | ty, .cast (source := source) _ value => scalarType source && scalarType ty && scalarExpr value
  | _, .letE (source := source) _ value body =>
    scalarType source && scalarExpr value && scalarExpr body
  | _, .assertE condition body => scalarExpr condition && scalarExpr body
  | _, .copyValue value | _, .disclose _ value => scalarExpr value
  | _, .eq (ty := ty) a b => scalarType ty && scalarExpr a && scalarExpr b
  | ty, .select c a b => scalarType ty && scalarExpr c && scalarExpr a && scalarExpr b
  | _, _ => Bool.false

/-- The replacement theorem has no rule for a conjunction. This writes each one as a selection,
which has the same value. -/
def flat : {ty : Ty} → Expr ty → Expr ty
  | _, .boolAnd a b => .select (flat a) (flat b) (.bool Bool.false)
  | _, .boolOr a b => .select (flat a) (.bool Bool.true) (flat b)
  | _, .boolXor a b => .eq (.eq (flat a) (flat b)) (.bool Bool.false)
  | _, .ult a b => .ult (flat a) (flat b)
  | _, .add a b => .add (flat a) (flat b)
  | _, .mul a b => .mul (flat a) (flat b)
  | _, .sub a b => .sub (flat a) (flat b)
  | _, .uadd a b => .uadd (flat a) (flat b)
  | _, .usub a b => .usub (flat a) (flat b)
  | _, .umul a b => .umul (flat a) (flat b)
  | _, .eq a b => .eq (flat a) (flat b)
  | _, .cast target a => .cast target (flat a)
  | _, .copyValue a => .copyValue (flat a)
  | _, .disclose span a => .disclose span (flat a)
  | _, .letE name a b => .letE name (flat a) (flat b)
  | _, .assertE a b => .assertE (flat a) (flat b)
  | _, .select a b d => .select (flat a) (flat b) (flat d)
  | _, e => e

theorem flat_scalar {ty : Ty} (e : Expr ty) (ok : scalarExpr e = Bool.true) :
    ScalarExpression (flat e) := by
  have kind {ty : Ty} (ok : scalarType ty = Bool.true) : ScalarType ty := by
    cases ty <;> first | contradiction | constructor
  fun_induction scalarExpr e
  all_goals try simp only [Bool.and_eq_true, reduceCtorEq] at ok
  all_goals simp only [flat]
  all_goals constructor
  all_goals try exact .eq _ _ .bool (by simp_all) (by simp_all)
  all_goals first | assumption | exact ScalarType.bool | exact .bool _ | exact kind (by simp_all) |
    simp_all

private theorem flat_eval {ty : Ty} {e : Expr ty} (ok : scalarExpr e = Bool.true)
    (env : EvalEnv) : (flat e).eval ctx env = e.eval ctx env := by
  fun_induction scalarExpr e generalizing env <;> simp_all [flat, Expr.eval]
  all_goals
    rename_i a b _ _
    cases a.eval ctx env <;> cases b.eval ctx env <;>
      first | rfl | (rename_i x y; cases x <;> cases y <;> rfl)

private theorem flat_zero {ty : Ty} : flat (GuardedExpression.zeroValue ty) =
    GuardedExpression.zeroValue ty := by
  unfold GuardedExpression.zeroValue
  split <;> rfl

private theorem flat_totalize {name : String} {ty : Ty} {e : Expr ty}
    (ok : scalarExpr e = Bool.true) :
    GuardedExpression.totalize (.ref name) (flat e) =
      flat (GuardedExpression.totalize (.ref name) e) := by
  fun_induction scalarExpr e <;>
    simp_all [flat, GuardedExpression.totalize, flat_zero, apply_ite]

/-- The name of the copied condition. No source name starts with this character. -/
def idleName : String := "%idle"

/-- A selection of zero while the copied condition is false. -/
def blankable {maximum : Nat} (copied : _root_.Bool) : Expr (.uint maximum) → _root_.Bool
  | .select (.ref c) _ (.uint _ 0) => copied && c = idleName
  | _ => Bool.false

/-- The same selection of a Native value. -/
def blankNative (copied : _root_.Bool) : Expr .native → _root_.Bool
  | .select (.ref c) _ (.native 0) => copied && c = idleName
  | _ => Bool.false

/-- A selection of truth while the copied condition is false. -/
def blankTrue (copied : _root_.Bool) : Expr .bool → _root_.Bool
  | .select (.ref c) _ (.bool Bool.true) => copied && c = idleName
  | _ => Bool.false

/-- Located expressions of this form evaluate. The flag says that the copied condition is in
scope and false. -/
def calm (copied : _root_.Bool) : {ty : Ty} → Expr ty → _root_.Bool
  | _, .native _ | _, .bool _ | _, .uint .. | _, .bytes32Literal _ | _, .ref _ => Bool.true
  | _, .disclose _ value => calm copied value
  | _, .letE name value body => name ≠ idleName && calm copied value && calm copied body
  | _, .cast (source := .uint _) .native value | _, .cast (source := .native) .native value =>
    calm copied value
  | _, .cast (source := .uint n) (.uint m) value =>
    calm copied value && (n ≤ m || blankable copied value)
  | _, .cast (source := .native) (.uint _) value => calm copied value && blankNative copied value
  | _, .usub a b => calm copied a && calm copied b && blankable copied a && blankable copied b
  | _, .add a b | _, .eq a b | _, .boolAnd a b | _, .uadd a b
  | _, .boolXor a b | _, .boolOr a b | _, .ult a b =>
    calm copied a && calm copied b
  | _, .assertE c body => calm copied c && blankTrue copied c && calm copied body
  | _, .select c a b => calm copied c && calm copied a && calm copied b
  | _, _ => Bool.false

/-- The copied condition is false when it is in scope. -/
def Off (ctx : EvalContext) (env : EvalEnv) (copied : _root_.Bool) : Prop :=
  copied = Bool.true → (Expr.ref (ty := .bool) idleName).eval ctx env = .ok Bool.false

private theorem ok_bind {α β : Type} {r : Except String α} {g : α → Except String β} {a : α}
    (ok : r = .ok a) : (r >>= g) = g a := by rw [ok]; rfl

private theorem blankable_zero {copied : _root_.Bool} {maximum : Nat} {e : Expr (.uint maximum)}
    {v : Nat} (ok : blankable copied e = Bool.true) (off : Off ctx env copied)
    (value : e.eval ctx env = .ok v) : v = 0 := by
  unfold blankable at ok
  split at ok <;> try contradiction
  rename_i c yes
  obtain ⟨here, rfl⟩ : copied = Bool.true ∧ c = idleName := by simpa using ok
  rw [Expr.eval, off here] at value
  cases picked : yes.eval ctx env with
  | error _ => rw [picked] at value; cases value
  | ok u =>
    rw [picked] at value
    simp only [Expr.eval, bind, Except.bind, pure, Except.pure] at value
    split at value <;> cases value
    rename_i zero_
    split at zero_ <;> cases zero_
    rfl

private theorem blankNative_zero {copied : _root_.Bool} {e : Expr .native} {v : Nat}
    (ok : blankNative copied e = Bool.true) (off : Off ctx env copied)
    (value : e.eval ctx env = .ok v) : v = 0 := by
  unfold blankNative at ok
  split at ok <;> try contradiction
  rename_i c yes
  obtain ⟨here, rfl⟩ : copied = Bool.true ∧ c = idleName := by simpa using ok
  rw [Expr.eval, off here] at value
  cases picked : yes.eval ctx env with
  | error _ => rw [picked] at value; cases value
  | ok u =>
    rw [picked] at value
    simp only [Expr.eval, bind, Except.bind, pure, Except.pure] at value
    split at value <;> cases value
    rename_i zero_
    split at zero_ <;> cases zero_
    rfl

private theorem blankTrue_true {copied : _root_.Bool} {e : Expr .bool} {v : _root_.Bool}
    (ok : blankTrue copied e = Bool.true) (off : Off ctx env copied)
    (value : e.eval ctx env = .ok v) : v = Bool.true := by
  unfold blankTrue at ok
  split at ok <;> try contradiction
  rename_i c yes
  obtain ⟨here, rfl⟩ : copied = Bool.true ∧ c = idleName := by simpa using ok
  rw [Expr.eval, off here] at value
  cases picked : yes.eval ctx env with
  | error _ => rw [picked] at value; cases value
  | ok u =>
    rw [picked, Expr.eval] at value
    exact (Except.ok.inj value).symm

theorem calm_eval (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx)
    (hash : Hash) (defined : ∀ step ∈ steps, Defines ctx w step) {copied : _root_.Bool} {fuel : Nat}
    {ty : Ty} {e : Expr ty} {f : Found} (found : locate steps fuel Γ e = some f)
    (bound : Bound ctx w Γ env) (off : Off ctx env copied) (still : calm copied e = Bool.true) :
    ∃ v, e.eval ctx env = .ok v := by
  induction fuel generalizing ty e Γ env f with
  | zero => cases found
  | succ fuel ih =>
    have whole {ty : Ty} {e : Expr ty} {Γ : Symbols} {env : EvalEnv} {f : Found}
        (found : locate steps fuel Γ e = some f) (bound : Bound ctx w Γ env)
        (off : Off ctx env copied) (still : calm copied e = Bool.true) :=
      locate_sound (hash := hash) modulus defined found bound
        (.inr ⟨law, ih found bound off still⟩)
    have some_ {α β : Type} {x : Option α} {g : α → Option β} {b : β}
        (h : (x >>= g) = some b) := Option.bind_eq_some_iff.mp h
    cases e
    case native n =>
      simp only [locate] at found
      obtain ⟨_, small, _⟩ := some_ found
      have small : n < Field.modulus := by simpa [guard] using small
      exact ⟨n, by simp [Expr.eval, modulus, small, pure, Except.pure]⟩
    case bool b => exact ⟨b, by simp [Expr.eval]⟩
    case uint maximum n =>
      simp only [locate] at found
      obtain ⟨_, small, _⟩ := some_ found
      have small : maximum ≤ ScalarPolicy.maxUint ∧ n ≤ maximum := by simpa [guard] using small
      have fits := Nat.lt_of_le_of_lt (Nat.le_trans small.2 small.1) ScalarPolicy.maxUint_lt_native
      exact ⟨n, by simp [Expr.eval, canonical_eq, modulus, small, fits, pure, Except.pure]⟩
    case bytes32Literal values =>
      simp only [locate] at found
      obtain ⟨_, ok, _⟩ := some_ found
      have ok : (values.length == 32 && values.all (· ≤ 255)) = Bool.true := by
        simpa [guard] using ok
      exact ⟨values, by simp only [Expr.eval, ok, ite_true]; rfl⟩
    case ref name =>
      simp only [locate] at found
      obtain ⟨⟨t, rep⟩, look, found⟩ := some_ found
      obtain ⟨_, same, _⟩ := some_ found
      have same : t = ty := by simpa [guard] using same
      subst same
      obtain ⟨v, at_, is⟩ := bound _ _ _ look
      exact ⟨v, ref_eval modulus at_ is⟩
    case disclose value =>
      simp only [locate] at found
      rw [Expr.eval]
      exact ih found bound off still
    case letE source name value body =>
      simp only [locate] at found
      obtain ⟨a, one_, found⟩ := some_ found
      obtain ⟨b, two, _⟩ := some_ found
      simp only [calm, Bool.and_eq_true, decide_eq_true_eq] at still
      obtain ⟨v, ran, is, _⟩ := whole one_ bound off still.1.2
      obtain ⟨u, last⟩ := ih two (bound.cons is)
        (fun here => by
          have off := off here
          rw [Expr.eval] at off ⊢
          rw [List.lookup_cons, beq_false_of_ne (Ne.symm still.1.1)]
          exact off) still.2
      exact ⟨u, by rw [Expr.eval, ok_bind ran]; exact last⟩
    case add a b =>
      simp only [locate] at found
      obtain ⟨_, one_, found⟩ := some_ found
      obtain ⟨_, two, _⟩ := some_ found
      simp only [calm, Bool.and_eq_true] at still
      obtain ⟨x, left⟩ := ih one_ bound off still.1
      obtain ⟨y, right⟩ := ih two bound off still.2
      have pos : (ctx.modulus == 0) = Bool.false := by rw [modulus]; rfl
      simp only [Expr.eval, pos, Bool.false_eq_true, ite_false]
      exact ⟨_, by rw [ok_bind left, ok_bind right]; rfl⟩
    case eq a b =>
      simp only [locate] at found
      obtain ⟨_, one_, found⟩ := some_ found
      obtain ⟨_, two, _⟩ := some_ found
      simp only [calm, Bool.and_eq_true] at still
      obtain ⟨x, left⟩ := ih one_ bound off still.1
      obtain ⟨y, right⟩ := ih two bound off still.2
      exact ⟨_, by rw [Expr.eval, ok_bind left, ok_bind right]; rfl⟩
    case boolAnd a b | boolOr a b | boolXor a b | ult a b =>
      simp only [locate] at found
      obtain ⟨_, one_, found⟩ := some_ found
      obtain ⟨_, two, _⟩ := some_ found
      simp only [calm, Bool.and_eq_true] at still
      obtain ⟨x, left⟩ := ih one_ bound off still.1
      obtain ⟨y, right⟩ := ih two bound off still.2
      exact ⟨_, by rw [Expr.eval, ok_bind left, ok_bind right]; rfl⟩
    case uadd m n a b =>
      simp only [locate] at found
      obtain ⟨_, small, found⟩ := some_ found
      have small : m + n ≤ ScalarPolicy.maxUint := by simpa [guard] using small
      obtain ⟨_, one_, found⟩ := some_ found
      obtain ⟨_, two, _⟩ := some_ found
      simp only [calm, Bool.and_eq_true] at still
      obtain ⟨x, left, isx, _⟩ := whole one_ bound off still.1
      obtain ⟨y, right, isy, _⟩ := whole two bound off still.2
      have goodx := isx.canonical modulus
      have goody := isy.canonical modulus
      simp only [canonical_eq, Bool.and_eq_true, decide_eq_true_eq] at goodx goody
      have within : x + y ≤ m + n := Nat.add_le_add goodx.1.2 goody.1.2
      have fits : x + y < ctx.modulus := modulus ▸ Nat.lt_of_le_of_lt
        (Nat.le_trans within small) ScalarPolicy.maxUint_lt_native
      exact ⟨(x + y : Nat), by
        rw [Expr.eval, ok_bind left, ok_bind right]
        exact ite_eq_left (by simp [small, within, fits])⟩
    case assertE c body =>
      simp only [locate] at found
      obtain ⟨_, one_, found⟩ := some_ found
      simp only [calm, Bool.and_eq_true] at still
      split at found <;> try contradiction
      obtain ⟨_, _, found⟩ := some_ found
      obtain ⟨_, two, _⟩ := some_ found
      obtain ⟨t, holds⟩ := ih one_ bound off still.1.1
      cases blankTrue_true still.1.2 off holds
      obtain ⟨x, last⟩ := ih two bound off still.2
      exact ⟨x, by rw [Expr.eval, ok_bind holds]; exact last⟩
    case select c a b =>
      simp only [locate] at found
      obtain ⟨_, zeroth, found⟩ := some_ found
      obtain ⟨_, one_, found⟩ := some_ found
      obtain ⟨_, two, _⟩ := some_ found
      simp only [calm, Bool.and_eq_true] at still
      obtain ⟨t, picked⟩ := ih zeroth bound off still.1.1
      obtain ⟨x, left⟩ := ih one_ bound off still.1.2
      obtain ⟨y, right⟩ := ih two bound off still.2
      exact ⟨_, by rw [Expr.eval, ok_bind picked, ok_bind left, ok_bind right]; rfl⟩
    case usub m n a b =>
      simp only [locate] at found
      obtain ⟨_, one_, found⟩ := some_ found
      obtain ⟨_, two, _⟩ := some_ found
      simp only [calm, Bool.and_eq_true] at still
      obtain ⟨x, left, is, _⟩ := whole one_ bound off still.1.1.1
      obtain ⟨y, right⟩ := ih two bound off still.1.1.2
      have good := is.canonical modulus
      cases blankable_zero still.1.2 off left
      cases blankable_zero still.2 off right
      refine ⟨(0 : Nat), ?_⟩
      rw [Expr.eval, ok_bind left, ok_bind right]
      exact ite_eq_left good
    case cast source value =>
      simp only [locate] at found
      cases source <;> cases ty <;> simp only [calm, reduceCtorEq] at still
      case native.native =>
        obtain ⟨x, ran, is, _⟩ := whole found bound off still
        have small : x < ctx.modulus := by simpa [canonical_eq] using is.canonical modulus
        exact ⟨x, by rw [Expr.eval]; exact (ok_bind ran).trans (ite_eq_left small)⟩
      case native.uint m =>
        obtain ⟨_, small, found⟩ := some_ found
        have small : m ≤ ScalarPolicy.maxUint := by simpa [guard] using small
        obtain ⟨_, located, _⟩ := some_ found
        simp only [Bool.and_eq_true] at still
        obtain ⟨x, ran⟩ := ih located bound off still.1
        cases blankNative_zero still.2 off ran
        have fits : 0 < ctx.modulus := by rw [modulus]; decide
        exact ⟨(0 : Nat), by
          rw [Expr.eval]
          exact (ok_bind ran).trans (ite_eq_left (by simp [small, fits]))⟩
      case uint.native m =>
        obtain ⟨x, ran, is, _⟩ := whole found bound off still
        have good := is.canonical modulus
        simp only [canonical_eq, Bool.and_eq_true, decide_eq_true_eq] at good
        exact ⟨x, by rw [Expr.eval]; exact (ok_bind ran).trans (ite_eq_left good.2)⟩
      case uint.uint n m =>
        obtain ⟨_, small, found⟩ := some_ found
        have small : m ≤ ScalarPolicy.maxUint := by simpa [guard] using small
        obtain ⟨_, located, _⟩ := some_ found
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at still
        obtain ⟨x, ran, is, _⟩ := whole located bound off still.1
        have good := is.canonical modulus
        simp only [canonical_eq, Bool.and_eq_true, decide_eq_true_eq] at good
        have within : x ≤ m := still.2.elim (Nat.le_trans good.1.2) fun blank =>
          blankable_zero blank off ran ▸ Nat.zero_le m
        exact ⟨x, by
          rw [Expr.eval]
          exact (ok_bind ran).trans (ite_eq_left (by simp [small, within, good.2]))⟩
    all_goals exact absurd still (by simp [calm])

/-! ### Copies of the operands -/

abbrev copy {ty : Ty} (e : Expr ty) : Expr ty := GuardedExpression.totalize (.ref idleName) e

/-- The compiler guards an expression of this form under a fresh name. -/
def guards {ty : Ty} (e : Expr ty) : _root_.Bool :=
  scalarExpr e && scalarExpr (copy e) && !(expressionNames (flat e)).contains idleName

/-- Evaluate an operand under a copy of the condition, as the compiler does. -/
def gate (c : Expr .bool) {ty : Ty} (e : Expr ty) : Expr ty :=
  if guards e then .letE idleName c (copy e) else e

/-- A required condition holds while the effect is inactive. -/
def gateRequire (c condition : Expr .bool) : Expr .bool :=
  if guards condition then
    .letE idleName c (.select (.ref idleName) (copy condition) (.bool Bool.true))
  else condition

def gateKeys (c : Expr .bool) (keys : List PathKey) : List PathKey :=
  keys.map fun | .mk ty e => .mk ty (gate c e)

private theorem copy_eval (modulus : ctx.modulus = Field.modulus) {c : Expr .bool}
    (on : c.eval ctx env = .ok Bool.true) {ty : Ty} {e : Expr ty} (ok : guards e = Bool.true) :
    (Expr.letE idleName c (copy e)).eval ctx env = e.eval ctx env := by
  simp only [guards, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at ok
  have active := GuardedScalarTotalization.eval_active_value ctx env (flat e)
    (flat_scalar e ok.1.1) c idleName ok.2 on modulus
  rw [flat_totalize ok.1.1, flat_eval ok.1.1] at active
  rw [← active, Expr.eval, Expr.eval]
  simp only [flat_eval ok.1.2]

theorem gate_eval (modulus : ctx.modulus = Field.modulus) {c : Expr .bool}
    (on : c.eval ctx env = .ok Bool.true) {ty : Ty} (e : Expr ty) :
    (gate c e).eval ctx env = e.eval ctx env := by
  unfold gate
  split
  · exact copy_eval modulus on ‹_›
  · rfl

private theorem copied_ref {b : _root_.Bool} :
    (Expr.ref (ty := .bool) idleName).eval ctx ((idleName, Value.pack .bool b) :: env) = .ok b := by
  simp [Expr.eval, Value.pack, Value.as, canonical_eq, pure, Except.pure]

theorem gateRequire_eval (modulus : ctx.modulus = Field.modulus) {c : Expr .bool}
    (on : c.eval ctx env = .ok Bool.true) (condition : Expr .bool) :
    (gateRequire c condition).eval ctx env = condition.eval ctx env := by
  unfold gateRequire
  split
  · rename_i ok
    rw [← copy_eval (e := condition) modulus on ok, Expr.eval, Expr.eval, ok_bind on, ok_bind on,
      Expr.eval, ok_bind copied_ref]
    cases (copy condition).eval ctx _ with
    | error _ => rfl
    | ok v =>
      exact (ok_bind (show (Expr.bool Bool.true).eval ctx _ = _ by rw [Expr.eval])).trans rfl
  · rfl

theorem gateKeys_eval (modulus : ctx.modulus = Field.modulus) {c : Expr .bool}
    (on : c.eval ctx env = .ok Bool.true) (keys : List PathKey) :
    (evaluator% evaluatePath) ctx env (gateKeys c keys) =
      (evaluator% evaluatePath) ctx env keys := by
  induction keys with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨ty, e⟩ := head
    change (evaluator% evaluatePath) ctx env (.mk ty (gate c e) :: gateKeys c rest) = _
    rw [path_cons, path_cons, gate_eval modulus on, ih]

def gateFields (c : Expr .bool) (values : List LedgerFieldExpr) : List LedgerFieldExpr :=
  values.map fun | .mk ty e => .mk ty (gate c e)

private theorem gate_field (modulus : ctx.modulus = Field.modulus) {c : Expr .bool}
    (on : c.eval ctx env = .ok Bool.true) {ty : Ty} (e : Expr ty) :
    (evaluator% evalLedgerField) ctx env (.mk ty (gate c e)) =
      (evaluator% evalLedgerField) ctx env (.mk ty e) := by
  rw [field_eval, field_eval, gate_eval modulus on]

theorem gateFields_eval (modulus : ctx.modulus = Field.modulus) {c : Expr .bool}
    (on : c.eval ctx env = .ok Bool.true) (values : List LedgerFieldExpr) :
    (gateFields c values).mapM ((evaluator% evalLedgerField) ctx env) =
      values.mapM ((evaluator% evalLedgerField) ctx env) := by
  induction values with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨ty, e⟩ := head
    change List.mapM _ (.mk ty (gate c e) :: gateFields c rest) = _
    rw [List.mapM_cons, List.mapM_cons, gate_field modulus on, ih]

theorem gateRecord_eval (modulus : ctx.modulus = Field.modulus) {c : Expr .bool}
    (on : c.eval ctx env = .ok Bool.true) (values : List LedgerFieldExpr) :
    (evaluator% evaluateRecordKey) ctx env (gateFields c values) =
      (evaluator% evaluateRecordKey) ctx env values := by
  rw [record_eval, record_eval]
  congr 1
  induction values with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨ty, e⟩ := head
    change List.mapM _ (.mk ty (gate c e) :: gateFields c rest) = _
    rw [List.mapM_cons, List.mapM_cons, gate_field modulus on, ih]
    rfl

/-- The effect with a guarded copy of every operand. -/
def gateAll (c : Expr .bool) : Effect → Effect
  | .readMap name dst kt vt key => .readMap name dst kt vt (gate c key)
  | .readMember name dst kt vt key => .readMember name dst kt vt (gate c key)
  | .readPath name dst keys ty => .readPath name dst (gateKeys c keys) ty
  | .memberPath name dst keys => .memberPath name dst (gateKeys c keys)
  | .mapSize name dst keys => .mapSize name dst (gateKeys c keys)
  | .mapIsEmpty name dst keys => .mapIsEmpty name dst (gateKeys c keys)
  | .counterRead name dst keys => .counterRead name dst (gateKeys c keys)
  | .counterLessThan name dst keys limit =>
    .counterLessThan name dst (gateKeys c keys) (gate c limit)
  | .counterBound name keys bound threshold =>
    .counterBound name (gateKeys c keys) bound (gate c threshold)
  | .counterAdjust name keys subtract amount =>
    .counterAdjust name (gateKeys c keys) subtract (gate c amount)
  | .writeCell name ty value => .writeCell name ty (gate c value)
  | .writeMap name kt vt key value => .writeMap name kt vt (gate c key) (gate c value)
  | .insertPath name keys ty value => .insertPath name (gateKeys c keys) ty (gate c value)
  | .writePath name keys ty value => .writePath name (gateKeys c keys) ty (gate c value)
  | .setInsert name keys => .setInsert name (gateKeys c keys)
  | .emptyMapPath name keys => .emptyMapPath name (gateKeys c keys)
  | .counterReset name keys => .counterReset name (gateKeys c keys)
  | .blockTimeCompare dst before deadline => .blockTimeCompare dst before (gate c deadline)
  | .readCompositePath name dst keys type fields =>
    .readCompositePath name dst (gateKeys c keys) type fields
  | .readRecordMapComposite name dst type values fields keys =>
    .readRecordMapComposite name dst type (gateFields c values) fields (gateKeys c keys)
  | .listHead name dst keys type fields => .listHead name dst (gateKeys c keys) type fields
  | .listLength name dst keys => .listLength name dst (gateKeys c keys)
  | .listPushFront name keys type items =>
    .listPushFront name (gateKeys c keys) type (gateFields c items)
  | .listPopFront name keys => .listPopFront name (gateKeys c keys)
  | .listReset name keys => .listReset name (gateKeys c keys)
  | .removePath name keys => .removePath name (gateKeys c keys)
  | .readRecordMap name dst ty values keys =>
    .readRecordMap name dst ty (gateFields c values) (gateKeys c keys)
  | .memberRecordMap name dst values keys =>
    .memberRecordMap name dst (gateFields c values) (gateKeys c keys)
  | .memberRecordSet name dst keys values =>
    .memberRecordSet name dst (gateKeys c keys) (gateFields c values)
  | .writeRecordMap name values ty value keys =>
    .writeRecordMap name (gateFields c values) ty (gate c value) (gateKeys c keys)
  | .writeRecordMapComposite name type values items keys => .writeRecordMapComposite name type
    (gateFields c values) (gateFields c items) (gateKeys c keys)
  | .writeCompositePath name keys type items =>
    .writeCompositePath name (gateKeys c keys) type (gateFields c items)
  | .setInsertRecord name keys values =>
    .setInsertRecord name (gateKeys c keys) (gateFields c values)
  | .removeRecordMap name values keys =>
    .removeRecordMap name (gateFields c values) (gateKeys c keys)
  | .removeRecordSet name keys values =>
    .removeRecordSet name (gateKeys c keys) (gateFields c values)
  | .emitEvent kind payload => .emitEvent kind (gate c payload)
  | .require condition => .require (gateRequire c condition)
  | effect => effect

theorem gateAll_act (modulus : ctx.modulus = Field.modulus) {c : Expr .bool}
    (on : c.eval ctx env = .ok Bool.true) (effect : Effect) :
    act ctx env state (gateAll c effect) = act ctx env state effect := by
  have keys := gateKeys_eval modulus on
  have value {ty : Ty} := gate_eval modulus on (ty := ty)
  have fields := gateFields_eval modulus on
  have record := gateRecord_eval modulus on
  cases effect <;> unfold gateAll <;> dsimp only
  case readRecordMap | readRecordMapComposite | memberRecordMap | memberRecordSet |
      writeRecordMap | writeRecordMapComposite | setInsertRecord | removeRecordMap |
      removeRecordSet =>
    rw [act_entry rfl, act_entry rfl]
    unfold runEffectWithEnv
    simp only [keys, value, fields, record]
  case «require» condition =>
    unfold act runEffectWithEnv
    simp only [gateRequire_eval modulus on]
  case blockTimeCompare =>
    unfold act runEffectWithEnv
    unfold_evaluator blockTimeResult
    simp only [value]
  case «counterLessThan» =>
    unfold act runEffectWithEnv
    unfold_evaluator counterLessThanValue
    simp only [keys, value]
  case readMap | readMember | readPath | memberPath | mapSize | mapIsEmpty | counterRead |
      counterBound | «counterAdjust» | writeCell | writeMap | insertPath | writePath |
      setInsert | emptyMapPath | counterReset | removePath | «emitEvent» | writeCompositePath |
      listLength | listPushFront | listPopFront | listReset | readCompositePath | listHead =>
    unfold act runEffectWithEnv
    simp only [keys, value, fields]

theorem gateAll_contextual (c : Expr .bool) (effect : Effect) :
    contextual (gateAll c effect) = contextual effect := by
  cases effect <;> rfl

/-- The name and type that a state read binds. -/
def readType : Effect → Option (String × Ty)
  | .readCell _ dst ty | .readMap _ dst _ ty _ | .readPath _ dst _ ty
  | .readRecordMap _ dst ty .. => some (dst, ty)
  | .readMember _ dst .. | .memberPath _ dst _ | .mapIsEmpty _ dst _
  | .blockTimeCompare dst .. | .counterLessThan _ dst .. | .memberRecordMap _ dst ..
  | .memberRecordSet _ dst .. =>
    some (dst, .bool)
  | .readContractAddress dst => some (dst, .bytes 32)
  | .mapSize _ dst _ | .counterRead _ dst _ | .listLength _ dst _ => some (dst, .uint (2 ^ 64 - 1))
  | _ => none

theorem gateAll_reads (c : Expr .bool) (effect : Effect) :
    readType (gateAll c effect) = readType effect := by
  cases effect <;> rfl

theorem gateAll_binds (c : Expr .bool) (effect : Effect) :
    bindsAll (gateAll c effect) = bindsAll effect := by
  cases effect <;> rfl

/-! ### The rows of an inactive effect -/

/-- A located copy whose rows accept while the condition is false. -/
def steady (steps : List Step) (Γ : Symbols) (c : Expr .bool) {ty : Ty} (e : Expr ty) :
    Option Found := do
  guard (if guards e then calm Bool.true (copy e) else calm Bool.false e)
  locate steps fuel Γ (gate c e)

/-- The operands of an effect. -/
def operands : Effect → List (Sigma Expr)
  | .readMap _ _ kt _ key | .readMember _ _ kt _ key => [⟨kt, key⟩]
  | .readPath _ _ keys _ | .memberPath _ _ keys | .mapSize _ _ keys | .mapIsEmpty _ _ keys
  | .counterRead _ _ keys | .setInsert _ keys | .emptyMapPath _ keys | .counterReset _ keys
  | .removePath _ keys | .listLength _ _ keys | .listPopFront _ keys | .listReset _ keys
  | .readCompositePath _ _ keys _ _ | .listHead _ _ keys _ _ => paths keys
  | .blockTimeCompare _ _ deadline => [⟨_, deadline⟩]
  | .counterLessThan _ _ keys limit => ⟨_, limit⟩ :: paths keys
  | .counterBound _ keys _ threshold => ⟨_, threshold⟩ :: paths keys
  | .counterAdjust _ keys _ amount => ⟨_, amount⟩ :: paths keys
  | .writeCell _ ty value => [⟨ty, value⟩]
  | .writeMap _ kt vt key value => [⟨kt, key⟩, ⟨vt, value⟩]
  | .insertPath _ keys ty value | .writePath _ keys ty value => ⟨ty, value⟩ :: paths keys
  | .emitEvent kind payload => [⟨.bytes kind.payloadSize, payload⟩]
  | .readRecordMap _ _ _ values keys | .memberRecordMap _ _ values keys
  | .readRecordMapComposite _ _ _ values _ keys
  | .memberRecordSet _ _ keys values | .setInsertRecord _ keys values
  | .removeRecordMap _ values keys | .removeRecordSet _ keys values
  | .writeCompositePath _ keys _ values | .listPushFront _ keys _ values =>
    fields values ++ paths keys
  | .writeRecordMap _ values ty value keys => ⟨ty, value⟩ :: fields values ++ paths keys
  | .writeRecordMapComposite _ _ values items keys => fields values ++ fields items ++ paths keys
  | _ => []
where
  paths (keys : List PathKey) : List (Sigma Expr) := keys.map fun | .mk ty e => ⟨ty, e⟩
  fields (values : List LedgerFieldExpr) : List (Sigma Expr) := values.map fun | .mk ty e => ⟨ty, e⟩

/-- The rows and flags that accept while the condition of an effect is false. -/
def idle (steps : List Step) (Γ : Symbols) (c : Expr .bool) (effect : Effect) :
    List Step × List Operand :=
  let found := (operands effect).filterMap fun e => steady steps Γ c e.2
  let asserted := match effect with
    | .require condition => if guards condition && calm Bool.true (copy condition) then
        match locate steps fuel Γ (gateRequire c condition) with
        | some ⟨.field a, rows, bits⟩ => [⟨.field a, instr (.assert a) :: rows, a :: bits⟩]
        | _ => []
      else []
    | _ => []
  ((asserted ++ found).flatMap (·.rows), (asserted ++ found).flatMap (·.bits))

/-- Every row accepts, or the source operations that the check admits are available. -/
abbrev Side (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Step) : Prop :=
  (∀ step ∈ steps, Holds ctx hash w step) ∨ Coordinates ctx

private theorem copy_idle (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (law : Coordinates ctx) {c : Expr .bool}
    (off : c.eval ctx env = .ok Bool.false) (bound : Bound ctx w Γ env) {ty : Ty} {e : Expr ty}
    {f : Found} {n : Nat} (hash : Hash)
    (found : locate steps (n + 1) Γ (.letE idleName c e) = some f)
    (still : calm Bool.true e = Bool.true) :
    ∃ v, (Expr.letE idleName c e).eval ctx env = .ok v := by
  simp only [locate] at found
  obtain ⟨a, one_, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨b, two, _⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨v, ran, is, _⟩ := locate_sound (hash := hash) modulus defined one_ bound
    (.inr ⟨law, _, off⟩)
  cases Except.ok.inj (off.symm.trans ran)
  obtain ⟨u, last⟩ := calm_eval modulus law hash defined two (bound.cons is)
    (fun _ => copied_ref) still
  exact ⟨u, by rw [Expr.eval, ok_bind off]; exact last⟩

private theorem steady_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (side : Side ctx hash w steps)
    {c : Expr .bool} (off : c.eval ctx env = .ok Bool.false) (bound : Bound ctx w Γ env) {ty : Ty}
    {e : Expr ty} {f : Found} (found : steady steps Γ c e = some f) : f.Ok ctx hash w := by
  obtain ⟨_, still, found⟩ := Option.bind_eq_some_iff.mp found
  have still : (if guards e then calm Bool.true (copy e) else calm Bool.false e) = Bool.true := by
    simpa [guard] using still
  obtain ⟨_, _, _, ok⟩ := locate_sound (hash := hash) modulus defined found bound
    (side.imp id fun law => ⟨law, by
      unfold gate at found ⊢
      split at still
      · rename_i ok
        rw [ite_eq_left ok] at found ⊢
        exact copy_idle modulus defined law off bound hash found still
      · rename_i ok
        rw [ite_eq_right ok] at found ⊢
        exact calm_eval (copied := Bool.false) modulus law hash defined found bound
          (fun here => absurd here (by decide)) still⟩)
  exact ok

/-- The collected rows accept while the condition is false. -/
theorem idle_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (side : Side ctx hash w steps)
    {c : Expr .bool} (off : c.eval ctx env = .ok Bool.false) (bound : Bound ctx w Γ env)
    (effect : Effect) :
    (∀ step ∈ (idle steps Γ c effect).1, Holds ctx hash w step) ∧
      ∀ a ∈ (idle steps Γ c effect).2, a.read w.native = zero ∨ a.read w.native = one := by
  have each (f : Found) (inside : f ∈ (operands effect).filterMap fun e => steady steps Γ c e.2) :
      f.Ok ctx hash w := by
    obtain ⟨e, _, found⟩ := List.mem_filterMap.mp inside
    exact steady_sound modulus defined side off bound found
  have both (l : List Found) (all : ∀ f ∈ l, f.Ok ctx hash w) :
      (∀ step ∈ l.flatMap (·.rows), Holds ctx hash w step) ∧
        ∀ a ∈ l.flatMap (·.bits), a.read w.native = zero ∨ a.read w.native = one := by
    constructor <;> intro x inside <;> obtain ⟨f, there, inside⟩ := List.mem_flatMap.mp inside
    · exact (all f there).rows x inside
    · exact (all f there).bits x inside
  unfold idle
  refine both _ (List.forall_mem_append.mpr ⟨?_, each⟩)
  split <;> try exact List.forall_mem_nil _
  rename_i condition
  split <;> try exact List.forall_mem_nil _
  rename_i ok
  rw [Bool.and_eq_true] at ok
  split <;> try exact List.forall_mem_nil _
  rename_i a rows bits found
  refine List.forall_mem_singleton.mpr ?_
  rw [gateRequire, ite_eq_left ok.1] at found
  obtain ⟨v, value, is, fine⟩ := locate_sound (hash := hash) modulus defined found bound
    (side.imp id fun law => ⟨law, copy_idle modulus defined law off bound hash found (by
      simp [calm, ok.2])⟩)
  have holds : v = Bool.true := by
    rw [Expr.eval, ok_bind off, Expr.eval, ok_bind copied_ref] at value
    cases ran : (copy condition).eval ctx ((idleName, Value.pack .bool Bool.false) :: env) with
    | error _ => rw [ran] at value; cases value
    | ok u =>
      rw [ran, Expr.eval] at value
      exact (Except.ok.inj value).symm
  have at_ : a.read w.native = one := by rw [show a.read w.native = bit v from is, holds]; rfl
  refine ⟨List.forall_mem_cons.mpr ⟨?_, fine.rows⟩, List.forall_mem_cons.mpr ⟨.inr at_, fine.bits⟩⟩
  change a.read w.native ≠ zero
  rw [at_]
  exact zero_ne_one.symm

end Noctium.EffectCall
