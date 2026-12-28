import Noctium.Verification.ReuseAccess
import Noctium.Verification.HelperSimulation

/-!
Run the lowered typed IR on terms. Each step here is related to `Expr.eval`, the
evaluator the rest of the compiler's proofs use.
-/

namespace Noctium.Verification.HelperTarget

open Helpers HelperSource HelperSymbolic HelperSimulation

elab "open_semantics " names:ident+ : command => do
  ReuseAccess.openPrivate `Noctium.Semantics `Noctium names

open_semantics scalarCast scalarNumber sameValue canonical

/-- The number of a scalar. -/
def num : (ty : Ty) → ty.Denote → Nat
  | .native, value | .uint _, value => value
  | .bool, value => bit value
  | _, _ => 0

/-- Values bound by effects and lets, latest first. Inputs are not listed. -/
abbrev Env := List (String × Ty × Sym)

def environment (model : Model) (env : Env) : EvalEnv :=
  env.map (fun binding => (binding.1, encode binding.2.1 (binding.2.2.denote model))) ++
    model.values

/-- Give a number a type. The IR checks the range again at each use. -/
def retype (value : Sym) : Ty → SymRun Sym
  | .native => do
    bounded symbolic value (Field.modulus - 1)
    pure value
  | ty => convert symbolic value ty

def reference (inputs : List (String × Ty)) (env : Env) (name : String) (ty : Ty) : SymRun Sym :=
  match env.lookup name with
  | some (found, value) =>
    if found = ty then retype value ty else unsupported symbolic "value type mismatch"
  | none =>
    if inputs.any (· = (name, ty)) ∧ scalarTy ty then pure (.input name ty)
    else unsupported symbolic "unbound value"

/-- Evaluate an expression of the scalar fragment. Both arms of a select run
before its condition picks one. -/
def expression (inputs : List (String × Ty)) {ty : Ty} (env : Env) : Expr ty → SymRun Sym
  | .native n =>
    if n < Field.modulus then pure (.const n) else unsupported symbolic "noncanonical literal"
  | .bool b => pure (.const (bit b))
  | .uint maximum n =>
    if n ≤ maximum ∧ maximum ≤ ScalarPolicy.maxUint then pure (.const n)
    else unsupported symbolic "noncanonical literal"
  | .boolAnd left right => do
    pure (symbolic.op .and (← expression inputs env left) (← expression inputs env right))
  | .boolOr left right => do
    pure (symbolic.op .or (← expression inputs env left) (← expression inputs env right))
  | .boolXor left right => do
    pure (symbolic.op .xor (← expression inputs env left) (← expression inputs env right))
  | .ref (ty := ty) name => reference inputs env name ty
  | .add left right => do
    pure (symbolic.op (.field .add) (← expression inputs env left) (← expression inputs env right))
  | .sub left right => do
    pure (symbolic.op (.field .sub) (← expression inputs env left) (← expression inputs env right))
  | .mul left right => do
    pure (symbolic.op (.field .mul) (← expression inputs env left) (← expression inputs env right))
  | .uadd (m := m) (n := n) left right => do
    let left ← expression inputs env left
    let right ← expression inputs env right
    retype (symbolic.op (.natural .add) left right) (.uint (m + n))
  | .umul (m := m) (n := n) left right => do
    let left ← expression inputs env left
    let right ← expression inputs env right
    retype (symbolic.op (.natural .mul) left right) (.uint (m * n))
  | .usub (m := m) left right => do
    let left ← expression inputs env left
    let right ← expression inputs env right
    require symbolic (symbolic.op .le right left) "unsigned subtraction underflow"
    retype (symbolic.op (.natural .sub) left right) (.uint m)
  | .cast (source := source) target value =>
    if scalarTy source ∧ scalarTy target then do
      let value ← expression inputs env value
      retype value target
    else unsupported symbolic "cast is outside the fragment"
  | .letE (source := source) name value body =>
    if scalarTy source then do
      let value ← expression inputs env value
      expression inputs ((name, source, value) :: env) body
    else unsupported symbolic "let is outside the fragment"
  | .assertE condition body => do
    require symbolic (← expression inputs env condition) "helper assertion failed"
    expression inputs env body
  | .copyValue value | .disclose _ value => expression inputs env value
  | .eq (ty := ty) left right =>
    if scalarTy ty then do
      pure (symbolic.op .eq (← expression inputs env left) (← expression inputs env right))
    else unsupported symbolic "equality is outside the fragment"
  | .select condition yes no => do
    let condition ← expression inputs env condition
    let yes ← expression inputs env yes
    let no ← expression inputs env no
    if ← symbolic.choose condition then pure yes else pure no
  | .poseidon2 domain left right =>
    if domain < Field.modulus then do
      let left ← expression inputs env left
      let right ← expression inputs env right
      symbolic.poseidon domain left right
    else unsupported symbolic "noncanonical hash domain"
  | .ult left right => do
    pure (symbolic.op .lt (← expression inputs env left) (← expression inputs env right))
  | _ => unsupported symbolic "expression is outside the scalar fragment"

/-- An evaluator result as a run that leaves the ledger alone. -/
def ofResult {α β : Type} (meaning : α → β) : Except String α → Run β
  | .ok value => pure (meaning value)
  | .error message => throw (.failed message)

abbrev evaluated (ctx : EvalContext) (env : EvalEnv) {ty : Ty} (value : Expr ty) : Run Nat :=
  ofResult (num ty) (value.eval ctx env)

/-- Two runs agree when they give the same result or both fail. -/
def Agrees {α : Type} (left right : Except Fault α) : Prop :=
  left = right ∨
    ∃ message message', left = .error (.failed message) ∧ right = .error (.failed message')

theorem Agrees.failed {α : Type} {message message' : String} :
    Agrees (.error (.failed message) : Except Fault α) (.error (.failed message')) :=
  .inr ⟨_, _, rfl, rfl⟩

/-- Replace a concrete run by one that differs only in its failure messages. -/
theorem Sim.same {model : Model} {path : Path} {α β : Type} {meaning : β → α}
    {concrete concrete' : Run α} {symbolic : SymRun β}
    (same : ∀ state, Agrees (concrete state) (concrete' state))
    (sim : Sim model path meaning concrete' symbolic) :
    Sim model path meaning concrete symbolic := by
  intro state
  have step := sim state
  rcases same (state.denote model) with equal | ⟨message, message', failed, failed'⟩
  · rw [equal]
    exact step
  · cases ran : symbolic path state with
    | ok result =>
      simp only [ran, failed'] at step
      cases step
    | error stop =>
      cases stop with
      | need => trivial
      | fault fault =>
        cases fault with
        | unsupported => trivial
        | failed => exact ⟨message, failed⟩

section

variable {model : Model} {path : Path} {ctx : EvalContext} {inputs : List (String × Ty)}

/-- The inputs the caller supplied have their declared types and ranges. -/
def Declared (inputs : List (String × Ty)) (values : EvalEnv) : Prop :=
  ∀ input ∈ inputs, (inputValue values input.1 input.2).isSome

/-- A checked bound, as the run that tests it and as a plain conditional. -/
theorem admitted_run (value maximum : Nat) (state : LedgerState) :
    (bounded (actual model) value maximum >>= fun _ => pure value : Run Nat) state =
      if value ≤ maximum then .ok (value, state)
      else .error (.failed "value exceeds its unsigned bound") := by
  unfold bounded require
  change ((if ((bit (decide (value ≤ maximum)) != 0) = true) then _ else _ : Run Unit) state).bind _
    = _
  rw [bit_ne_zero]
  by_cases small : value ≤ maximum <;> simp [small] <;> rfl

theorem require_run (condition : Bool) (message : String) :
    require (actual model) (bit condition) message =
      if condition then pure () else throw (.failed message) := by
  cases condition <;> rfl

theorem retype_sim (field : ctx.modulus = Field.modulus) (holds : Holds model path) (value : Sym)
    (ty : Ty) :
    Sim model path (Sym.denote model) (ofResult (num ty) (scalarCast ctx ty (value.denote model)))
      (retype value ty) := by
  have positive : 0 < Field.modulus := by decide
  have separate := ScalarPolicy.maxUint_lt_native
  have bounded (maximum : Nat) := Sim.bind (meaning' := Sym.denote model)
    (next := fun _ => pure (value.denote model)) (next' := fun _ => pure value)
    (bounded_sim holds value maximum) fun _ => Sim.pure rfl
  cases ty with
  | native =>
    refine Sim.same (fun state => ?_) (bounded (Field.modulus - 1))
    rw [admitted_run]
    simp only [scalarCast, field]
    by_cases small : value.denote model < Field.modulus
    · left
      rw [ite_eq_left small, ite_eq_left (by omega)]
      rfl
    · right
      rw [ite_eq_right small, ite_eq_right (by omega)]
      exact ⟨_, _, rfl, rfl⟩
  | bool => exact boolean_sim holds value
  | uint maximum =>
    simp only [retype, convert]
    split
    · next supported =>
      refine Sim.same (fun state => ?_) (bounded maximum)
      rw [admitted_run]
      simp only [scalarCast, field]
      by_cases small : value.denote model ≤ maximum
      · left
        rw [ite_eq_left (by simp [supported, small]; omega), ite_eq_left small]
        rfl
      · right
        rw [ite_eq_right (by simp [small]), ite_eq_right small]
        exact ⟨_, _, rfl, rfl⟩
    · exact Sim.unsupported
  | _ => exact Sim.unsupported

theorem lookup_environment (env : Env) (name : String) :
    (environment model env).lookup name =
      ((env.lookup name).map fun found => encode found.1 (found.2.denote model)).or
        (model.values.lookup name) := by
  induction env with
  | nil => rfl
  | cons binding rest ih =>
    obtain ⟨bound, ty, value⟩ := binding
    simp only [environment, List.map_cons, List.cons_append, List.lookup_cons] at ih ⊢
    cases name == bound
    · exact ih
    · rfl

/-- Reading a bound value checks the same range as a cast to its type. -/
theorem reference_run (field : ctx.modulus = Field.modulus) {env : EvalEnv} {name : String}
    {ty : Ty} {number : Nat} (scalar : scalarTy ty = true)
    (bound : env.lookup name = some (encode ty number)) (state : LedgerState) :
    Agrees (evaluated ctx env (.ref (ty := ty) name) state)
      (ofResult (num ty) (scalarCast ctx ty number) state) := by
  simp only [evaluated, Expr.eval, bound]
  cases ty with
  | native =>
    by_cases small : number < Field.modulus
    · left
      simp [encode, Value.as, canonical, scalarCast, field, small, ofResult, num]
    · right
      simp only [encode, Value.as, canonical, scalarCast, field, small]
      exact ⟨_, _, rfl, rfl⟩
  | bool => left; rfl
  | uint maximum =>
    simp only [encode, Value.as, beq_self_eq_true, ite_true, canonical, scalarCast]
    by_cases fits :
      (maximum ≤ ScalarPolicy.maxUint && number ≤ maximum && number < ctx.modulus) = true
    · simp only [fits]
      exact .inl rfl
    · simp only [fits]
      exact .failed
  | _ => cases scalar

theorem input_run (field : ctx.modulus = Field.modulus) {env : EvalEnv} {name : String} {ty : Ty}
    (scalar : scalarTy ty = true) (listed : (inputValue env name ty).isSome) :
    evaluated ctx env (.ref (ty := ty) name) = pure ((inputValue env name ty).getD 0) := by
  have separate := ScalarPolicy.maxUint_lt_native
  unfold inputValue at listed ⊢
  simp only [evaluated, Expr.eval]
  cases found : env.lookup name with
  | none => simp [found] at listed
  | some value =>
    simp only [found, Option.bind_eq_bind, Option.bind_some] at listed ⊢
    unfold decode at listed ⊢
    split at listed
    · next n =>
      by_cases small : n < Field.modulus
      · simp [Value.as, canonical, field, small, ofResult, num]
        rfl
      · simp [small] at listed
    · rfl
    · next maximum other n =>
      by_cases small : maximum = other ∧ n ≤ maximum ∧ maximum ≤ ScalarPolicy.maxUint
      · have fits : n < Field.modulus := by omega
        obtain ⟨rfl, small⟩ := small
        simp [Value.as, canonical, field, small, fits, ofResult, num]
        rfl
      · simp [small] at listed
    · cases listed

theorem reference_sim (field : ctx.modulus = Field.modulus) (holds : Holds model path)
    (declared : Declared inputs model.values) (env : Env) (name : String) (ty : Ty) :
    Sim model path (Sym.denote model) (evaluated ctx (environment model env) (.ref (ty := ty) name))
      (reference inputs env name ty) := by
  have bound := lookup_environment (model := model) env name
  unfold reference
  split
  · next found value known =>
    simp only [known, Option.map_some, Option.some_or] at bound
    split
    · next same =>
      cases scalar : scalarTy found with
      | true =>
        subst same
        exact Sim.same (reference_run field scalar bound) (retype_sim field holds value found)
      | false =>
        subst same
        cases found <;> first | exact Sim.unsupported | (cases scalar; done) | skip
        simp only [scalarTy, decide_eq_false_iff_not] at scalar
        simp only [retype, convert, scalar, ite_false]
        exact Sim.unsupported
    · exact Sim.unsupported
  · next unknown =>
    simp only [unknown, Option.map_none, Option.none_or] at bound
    split
    · next listed =>
      obtain ⟨listed, scalar⟩ := listed
      simp only [List.any_eq_true, decide_eq_true_eq] at listed
      obtain ⟨_, listed, rfl⟩ := listed
      have known := input_run field (env := environment model env) scalar
        (by rw [inputValue, bound]; exact declared _ listed)
      rw [known, inputValue, bound]
      exact Sim.pure (by rw [Sym.denote]; rfl)
    · exact Sim.unsupported

theorem binary_sim {a b ty : Ty} {env : EvalEnv} {left : Expr a} {right : Expr b} {both : Expr ty}
    {left' right' : SymRun Sym} {next : Nat → Nat → Run Nat} {next' : Sym → Sym → SymRun Sym}
    (leftSim : Sim model path (Sym.denote model) (evaluated ctx env left) left')
    (rightSim : Sim model path (Sym.denote model) (evaluated ctx env right) right')
    (split : evaluated ctx env both =
      evaluated ctx env left >>= fun x => evaluated ctx env right >>= fun y => next x y)
    (step : ∀ x y, Sim model path (Sym.denote model)
      (next (x.denote model) (y.denote model)) (next' x y)) :
    Sim model path (Sym.denote model) (evaluated ctx env both)
      (left' >>= fun x => right' >>= fun y => next' x y) := by
  rw [split]
  exact Sim.bind leftSim fun x => Sim.bind rightSim fun y => step x y

theorem op_sim (op : Op) {a b ty : Ty} {env : EvalEnv} {left : Expr a} {right : Expr b}
    {both : Expr ty} {left' right' : SymRun Sym}
    (leftSim : Sim model path (Sym.denote model) (evaluated ctx env left) left')
    (rightSim : Sim model path (Sym.denote model) (evaluated ctx env right) right')
    (split : evaluated ctx env both = evaluated ctx env left >>= fun x =>
      evaluated ctx env right >>= fun y => pure (op.apply x y)) :
    Sim model path (Sym.denote model) (evaluated ctx env both)
      (left' >>= fun x => right' >>= fun y => pure (symbolic.op op x y)) :=
  binary_sim leftSim rightSim split fun x y => Sim.pure (op_denote op x y)

/-- An operation whose result must fit its type. -/
theorem checked_op_sim (field : ctx.modulus = Field.modulus) (holds : Holds model path) (op : Op)
    {a b ty : Ty} {env : EvalEnv} {left : Expr a} {right : Expr b}
    {both : Expr ty} {left' right' : SymRun Sym}
    (leftSim : Sim model path (Sym.denote model) (evaluated ctx env left) left')
    (rightSim : Sim model path (Sym.denote model) (evaluated ctx env right) right')
    (split : evaluated ctx env both = evaluated ctx env left >>= fun x =>
      evaluated ctx env right >>= fun y =>
        ofResult (num ty) (scalarCast ctx ty (op.apply x y))) :
    Sim model path (Sym.denote model) (evaluated ctx env both)
      (left' >>= fun x => right' >>= fun y => retype (symbolic.op op x y) ty) :=
  binary_sim leftSim rightSim split fun x y => by
    have step := retype_sim field holds (symbolic.op op x y) ty
    rw [← op_denote] at step
    exact step

theorem expression_sim (field : ctx.modulus = Field.modulus) (hash : ctx.poseidon2 = model.hash)
    (holds : Holds model path) (declared : Declared inputs model.values) {ty : Ty} (env : Env)
    (value : Expr ty) :
    Sim model path (Sym.denote model) (evaluated ctx (environment model env) value)
      (expression inputs env value) := by
  have nonzero : (ctx.modulus == 0) = false := by rw [field]; decide
  fun_induction expression inputs env value
  case case1 env n small =>
    have : evaluated ctx (environment model env) (.native n) = pure n := by
      simp [evaluated, Expr.eval, field, small, ofResult, num, pure, Except.pure]
    rw [this]
    exact Sim.pure (by rw [Sym.denote])
  case case3 env b =>
    have : evaluated ctx (environment model env) (.bool b) = pure (bit b) := by
      simp [evaluated, Expr.eval, ofResult, num]
    rw [this]
    exact Sim.pure (by rw [Sym.denote])
  case case4 env maximum n small =>
    have separate := ScalarPolicy.maxUint_lt_native
    have fits : n < Field.modulus := by omega
    have : evaluated ctx (environment model env) (.uint maximum n) = pure n := by
      simp [evaluated, Expr.eval, canonical, field, small, fits, ofResult, num, pure, Except.pure]
    rw [this]
    exact Sim.pure (by rw [Sym.denote])
  case case6 env left right ihl ihr =>
    refine op_sim .and ihl ihr ?_
    simp only [evaluated, Expr.eval]
    cases left.eval ctx _ <;> cases right.eval ctx _ <;> try rfl
    next x y => cases x <;> cases y <;> rfl
  case case7 env left right ihl ihr =>
    refine op_sim .or ihl ihr ?_
    simp only [evaluated, Expr.eval]
    cases left.eval ctx _ <;> cases right.eval ctx _ <;> try rfl
    next x y => cases x <;> cases y <;> rfl
  case case8 env left right ihl ihr =>
    refine op_sim .xor ihl ihr ?_
    simp only [evaluated, Expr.eval]
    cases left.eval ctx _ <;> cases right.eval ctx _ <;> try rfl
    next x y => cases x <;> cases y <;> rfl
  case case9 => exact reference_sim field holds declared _ _ _
  case case10 env left right ihl ihr =>
    refine op_sim (.field .add) ihl ihr ?_
    simp only [evaluated, Expr.eval, nonzero]
    rw [field]
    cases left.eval ctx _ <;> cases right.eval ctx _ <;> rfl
  case case11 env left right ihl ihr =>
    refine op_sim (.field .sub) ihl ihr ?_
    simp only [evaluated, Expr.eval, nonzero]
    rw [field]
    cases left.eval ctx _ <;> cases right.eval ctx _ <;> rfl
  case case12 env left right ihl ihr =>
    refine op_sim (.field .mul) ihl ihr ?_
    simp only [evaluated, Expr.eval, nonzero]
    rw [field]
    cases left.eval ctx _ <;> cases right.eval ctx _ <;> rfl
  case case13 env m n left right ihl ihr =>
    refine checked_op_sim field holds (.natural .add) ihl ihr ?_
    simp only [evaluated, Expr.eval]
    cases left.eval ctx _ <;> cases right.eval ctx _ <;> rfl
  case case14 env m n left right ihl ihr =>
    refine checked_op_sim field holds (.natural .mul) ihl ihr ?_
    simp only [evaluated, Expr.eval]
    cases left.eval ctx _ <;> cases right.eval ctx _ <;> rfl
  case case21 ih => simpa only [evaluated, Expr.eval] using ih
  case case22 ih => simpa only [evaluated, Expr.eval] using ih
  case case15 env m n left right ihl ihr =>
    refine binary_sim (next := fun x y =>
      require (actual model) ((actual model).op .le y x) "unsigned subtraction underflow" >>=
        fun _ => ofResult (num (.uint m)) (scalarCast ctx (.uint m) (x - y))) ihl ihr ?_ ?_
    · simp only [evaluated, Expr.eval]
      cases left.eval ctx _ <;> cases right.eval ctx _ <;> try rfl
      next x y =>
        change _ = (require (actual model) (bit (decide (y ≤ x)))
          "unsigned subtraction underflow" >>= fun _ =>
            ofResult (num (.uint m)) (scalarCast ctx (.uint m) (x - y)) : Run Nat)
        rw [require_run]
        by_cases small : y ≤ x
        · have fine : ¬ x < y := Nat.not_lt_of_le small
          change ofResult _ (if x < y then _ else _) = _
          rw [ite_eq_right fine, decide_eq_true small]
          rfl
        · have low : x < y := Nat.lt_of_not_le small
          change ofResult _ (if x < y then _ else _) = _
          rw [ite_eq_left low, decide_eq_false small]
          rfl
    · intro x y
      rw [op_denote]
      refine Sim.bind (require_sim holds _ _) fun _ => ?_
      have step := retype_sim field holds (symbolic.op (.natural .sub) x y) (.uint m)
      rw [← op_denote] at step
      exact step
  case case16 env target source value scalar ih =>
    have split : evaluated ctx (environment model env) (.cast target value) =
        evaluated ctx (environment model env) value >>= fun x =>
          ofResult (num target) (scalarCast ctx target x) := by
      simp only [evaluated, Expr.eval]
      cases value.eval ctx _ <;> cases source <;> cases target <;>
        first | rfl | (simp [scalarTy] at scalar; done)
    rw [split]
    exact Sim.bind ih fun x => retype_sim field holds x target
  case case18 env ty source name value body scalar ihv ihb =>
    have split : evaluated ctx (environment model env) (.letE name value body) =
        evaluated ctx (environment model env) value >>= fun x =>
          evaluated ctx ((name, encode source x) :: environment model env) body := by
      simp only [evaluated, Expr.eval]
      cases value.eval ctx _ with
      | error => rfl
      | ok x =>
        cases source <;> first | rfl | (cases scalar; done) | skip
        cases x <;> rfl
    rw [split]
    exact Sim.bind ihv fun x => ihb x
  case case20 env ty condition body ihc ihb =>
    have split : evaluated ctx (environment model env) (.assertE condition body) =
        evaluated ctx (environment model env) condition >>= fun x =>
          require (actual model) x "helper assertion failed" >>= fun _ =>
            evaluated ctx (environment model env) body := by
      simp only [evaluated, Expr.eval]
      cases condition.eval ctx _ with
      | error => rfl
      | ok x => cases x <;> rfl
    rw [split]
    exact Sim.bind ihc fun x => Sim.bind (require_sim holds x _) fun _ => ihb
  case case23 env ty left right scalar ihl ihr =>
    refine op_sim .eq ihl ihr ?_
    simp only [evaluated, Expr.eval]
    cases left.eval ctx _ <;> cases right.eval ctx _ <;> try rfl
    next x y =>
      cases ty <;> first | rfl | (cases scalar; done) | skip
      cases x <;> cases y <;> rfl
  case case25 env ty condition yes no ihc ihy ihn =>
    have split : evaluated ctx (environment model env) (.select condition yes no) =
        evaluated ctx (environment model env) condition >>= fun c =>
          evaluated ctx (environment model env) yes >>= fun x =>
            evaluated ctx (environment model env) no >>= fun y =>
              (actual model).choose c >>= fun c => if c then pure x else pure y := by
      simp only [evaluated, Expr.eval]
      cases condition.eval ctx _ <;> cases yes.eval ctx _ <;> cases no.eval ctx _ <;> try rfl
      next c x y => cases c <;> rfl
    rw [split]
    exact Sim.bind ihc fun c => Sim.bind ihy fun x => Sim.bind ihn fun y =>
      Sim.choose holds (Sim.pure rfl) (Sim.pure rfl)
  case case26 env domain left right small ihl ihr =>
    refine Sim.same (concrete' := evaluated ctx (environment model env) left >>= fun x =>
      evaluated ctx (environment model env) right >>= fun y => (actual model).poseidon domain x y)
      (fun state => ?_) (Sim.bind ihl fun x => Sim.bind ihr fun y => poseidon_sim holds domain x y)
    have permitted : ¬ domain ≥ Field.modulus := by omega
    simp only [evaluated, Expr.eval, hash, field, permitted, ite_false]
    cases left.eval ctx _ <;> cases right.eval ctx _ <;> try exact .inl rfl
    next x y =>
      change Agrees (ofResult id ((model.hash domain x y).bind fun value =>
          if value ≥ Field.modulus then (throw _ >>= fun _ => pure value : Except String Nat)
          else pure value) state)
        (orFail (hashValue model.hash domain x y) _ state)
      unfold hashValue
      cases model.hash domain x y with
      | error => exact .failed
      | ok value =>
        simp only [Except.bind]
        by_cases fits : value < Field.modulus
        · rw [ite_eq_left fits, ite_eq_right (by omega)]
          exact .inl rfl
        · rw [ite_eq_right fits, ite_eq_left (by omega)]
          exact .failed
  case case28 env m n left right ihl ihr =>
    refine op_sim .lt ihl ihr ?_
    simp only [evaluated, Expr.eval]
    cases left.eval ctx _ <;> cases right.eval ctx _ <;> rfl
  all_goals exact Sim.unsupported

end

end Noctium.Verification.HelperTarget
