import Noctium.Verification.RelationExecution
import Noctium.Verification.ScalarCircuit

/-! Source expressions of a caller as terms over the relation's inputs. The
covered fragment is what a contract-call claim needs: native, unsigned and
`Bytes<32>` values, unsigned addition, casts, local bindings and the transient
hash. Every other expression is refused. -/

namespace Noctium.Verification.CallExpression

open NativeRelation RelationExecution

/-- Little-endian value of a byte list. -/
def littleEndian : List Nat → Nat
  | [] => 0
  | byte :: rest => byte + 256 * littleEndian rest

/-- The field elements of a value as the relation and the ledger carry it, or
nothing for a value outside its type. Bytes give the last byte, then the rest. -/
def words : (ty : Ty) → ty.Denote → Option (List Scalar)
  | .native, value => if value < Field.modulus then some [scalar value] else none
  | .uint maximum, value =>
    if maximum ≤ ScalarPolicy.maxUint ∧ value ≤ maximum ∧ value < Field.modulus then
      some [scalar value]
    else none
  | .bytes length, value =>
    if length = 32 ∧ value.length = 32 ∧ value.all (· ≤ 255) = _root_.Bool.true then
      some [scalar (value.getD 31 0), scalar (littleEndian (value.take 31))]
    else none
  | _, _ => none

private theorem littleEndian_lt {bytes : List Nat} (small : ∀ byte ∈ bytes, byte ≤ 255) :
    littleEndian bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => decide
  | cons byte rest ih =>
    have tail := ih fun other inside => small other (by simp [inside])
    have head := small byte (by simp)
    simp only [littleEndian, List.length_cons, Nat.pow_succ]
    omega

private theorem littleEndian_inj {left right : List Nat} (leftSmall : ∀ byte ∈ left, byte ≤ 255)
    (rightSmall : ∀ byte ∈ right, byte ≤ 255) (length : left.length = right.length)
    (same : littleEndian left = littleEndian right) : left = right := by
  induction left generalizing right with
  | nil => exact (List.length_eq_zero_iff.mp length.symm).symm
  | cons byte rest ih =>
    cases right with
    | nil => simp at length
    | cons other others =>
      have head := leftSmall byte (by simp)
      have head' := rightSmall other (by simp)
      simp only [littleEndian] at same
      obtain rfl : byte = other := by omega
      rw [ih (right := others) (fun byte inside => leftSmall byte (by simp [inside]))
        (fun byte inside => rightSmall byte (by simp [inside])) (by simpa using length) (by omega)]

private theorem scalar_val {value : Nat} (fits : value < Field.modulus) :
    (scalar value).val = value := Nat.mod_eq_of_lt fits

private theorem scalar_inj {left right : Nat} (leftFits : left < Field.modulus)
    (rightFits : right < Field.modulus) (same : scalar left = scalar right) : left = right := by
  rw [← scalar_val leftFits, ← scalar_val rightFits, same]

private theorem bytes_fit {value : List Nat} (length : value.length = 32)
    (small : ∀ byte ∈ value, byte ≤ 255) :
    value.getD 31 0 ≤ 255 ∧ littleEndian (value.take 31) ≤ 2 ^ 248 - 1 := by
  constructor
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact small _ (List.getElem_mem _)
  · have bound := littleEndian_lt (bytes := value.take 31)
      fun byte inside => small byte (List.mem_of_mem_take inside)
    rw [List.length_take, length, show 256 ^ min 31 32 = 2 ^ 248 by decide] at bound
    omega

/-- The carried field elements determine the value. -/
theorem words_inj {ty : Ty} {left right : ty.Denote} {carried : List Scalar}
    (first : words ty left = some carried) (second : words ty right = some carried) :
    left = right := by
  cases ty <;> simp only [words, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq]
    at first second
  case native =>
    obtain ⟨leftFits, rfl⟩ := first
    exact scalar_inj leftFits second.1 (by simpa using second.2.symm)
  case uint =>
    obtain ⟨⟨_, _, leftFits⟩, rfl⟩ := first
    exact scalar_inj leftFits second.1.2.2 (by simpa using second.2.symm)
  case bytes =>
    obtain ⟨⟨_, leftLength, leftSmall⟩, rfl⟩ := first
    obtain ⟨⟨_, rightLength, rightSmall⟩, same⟩ := second
    simp only [List.all_eq_true, decide_eq_true_eq] at leftSmall rightSmall
    simp only [List.cons.injEq, and_true] at same
    have leftFits := bytes_fit leftLength leftSmall
    have rightFits := bytes_fit rightLength rightSmall
    have wide : 2 ^ 248 < Field.modulus := by decide
    have high := scalar_inj (by omega) (by omega) same.1
    have low := littleEndian_inj (fun byte inside => rightSmall byte (List.mem_of_mem_take inside))
      (fun byte inside => leftSmall byte (List.mem_of_mem_take inside)) (by simp [*])
      (scalar_inj (by omega) (by omega) same.2)
    have split : ∀ {value : List Nat}, value.length = 32 →
        value = value.take 31 ++ [value.getD 31 0] := by
      intro value length
      conv => lhs; rw [← List.take_append_drop 31 value]
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    rw [split leftLength, split rightLength, high, low]

/-- What the type of a value says about its field elements. -/
def typed : Ty → List Term → List Condition
  | .uint maximum, [value] => [.atMost value maximum]
  | .bytes 32, [high, low] => [.atMost high 255, .atMost low (2 ^ 248 - 1)]
  | _, _ => []

variable {hash : Hash} {inputs : Assignment}

/-- Terms carry a value when they have its field elements. -/
abbrev Carries (hash : Hash) (inputs : Assignment) (ty : Ty) (value : ty.Denote)
    (terms : List Term) : Prop :=
  words ty value = some (terms.map (·.value hash inputs))

theorem typed_holds {ty : Ty} {value : ty.Denote} {terms : List Term}
    (carried : Carries hash inputs ty value terms) :
    ∀ condition ∈ typed ty terms, condition.Holds hash inputs := by
  unfold typed
  split
  case h_1 maximum term =>
    simp only [Carries, words, Option.ite_none_right_eq_some, Option.some.injEq, List.map_cons,
      List.map_nil, List.cons.injEq, and_true] at carried
    simp only [List.mem_singleton, forall_eq, Condition.Holds, ← carried.2,
      scalar_val carried.1.2.2]
    exact carried.1.2.1
  case h_2 high low =>
    simp only [Carries, words, Option.ite_none_right_eq_some, Option.some.injEq, List.map_cons,
      List.map_nil, List.cons.injEq, and_true, List.all_eq_true, decide_eq_true_eq] at carried
    obtain ⟨⟨_, length, small⟩, highSame, lowSame⟩ := carried
    have fits := bytes_fit length small
    have wide : 2 ^ 248 < Field.modulus := by decide
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Condition.Holds, ← highSame, ← lowSame]
    rw [scalar_val (by omega), scalar_val (by omega)]
    exact fits
  case h_3 => simp

/-- A source name with its type and the terms that carry its value. -/
abbrev Environment := List (String × Ty × List Term)

/-- Terms for an expression, and the conditions under which it evaluates. -/
abbrev Found := List Term × List Condition

/-- A cast needs a check unless the source type is already narrow enough. -/
def castConditions (source target : Ty) (value : Term) : Option (List Condition) :=
  match source, target with
  | .native, .native | .uint _, .native => some []
  | .native, .uint maximum =>
    if maximum ≤ ScalarPolicy.maxUint then some [.atMost value maximum] else none
  | .uint found, .uint maximum =>
    if maximum ≤ ScalarPolicy.maxUint then
      some (if found ≤ maximum then [] else [.atMost value maximum])
    else none
  | _, _ => none

mutual
def express (env : Environment) : {ty : Ty} → Expr ty → Option Found
  | _, .native value =>
    if value < Field.modulus then some ([.const (scalar value)], []) else none
  | _, .uint maximum value =>
    if maximum ≤ ScalarPolicy.maxUint ∧ value ≤ maximum ∧ value < Field.modulus then
      some ([.const (scalar value)], [])
    else none
  | _, .bytes32Literal values =>
    (words (.bytes 32) values).map fun carried => (carried.map .const, [])
  | ty, .ref name =>
    match env.lookup name with
    | some (found, terms) => if found = ty then some (terms, []) else none
    | none => none
  | _, .uadd (m := m) (n := n) left right =>
    if m + n ≤ ScalarPolicy.maxUint ∧ m + n < Field.modulus then
      match express env left, express env right with
      | some ([left], first), some ([right], second) => some ([left.plus right], first ++ second)
      | _, _ => none
    else none
  | _, .cast (source := source) target value =>
    match express env value with
    | some ([term], conditions) =>
      (castConditions source target term).map fun added => ([term], conditions ++ added)
    | _ => none
  | _, .letE (source := source) name value body =>
    match express env value with
    | some (terms, first) =>
      (express ((name, source, terms) :: env) body).map fun (result, second) =>
        (result, first ++ second)
    | none => none
  | _, .copyValue value => express env value
  | _, .disclose _ value => express env value
  | _, .transientHash values =>
    if values.length ≤ transientHashInputLimit values then
      (expressAll env values).map fun (terms, conditions) => ([.hash (.list terms)], conditions)
    else none
  | _, _ => none

def expressAll (env : Environment) : List (Expr .native) → Option Found
  | [] => some ([], [])
  | value :: rest =>
    match express env value, expressAll env rest with
    | some ([term], first), some (terms, second) => some (term :: terms, first ++ second)
    | _, _ => none
end

/-- The source context hashes field elements as the relation does. -/
structure Agreement (ctx : EvalContext) (hash : Hash) : Prop where
  modulus : ctx.modulus = Field.modulus
  transientHash : ∀ values : List Scalar,
    ctx.transientHash (values.map (·.val)) = .ok (hash values).val

/-- Every translated name has a source value which its terms carry. -/
def Matches (hash : Hash) (inputs : Assignment) (values : EvalEnv) (env : Environment) : Prop :=
  ∀ name ty terms, env.lookup name = some (ty, terms) →
    ∃ value : ty.Denote, values.lookup name = some (Value.pack ty value) ∧
      Carries hash inputs ty value terms

theorem Matches.cons {values : EvalEnv} {env : Environment} {ty : Ty} {value : ty.Denote}
    {terms : List Term} (name : String) (known : Matches hash inputs values env)
    (carried : Carries hash inputs ty value terms) :
    Matches hash inputs ((name, Value.pack ty value) :: values) ((name, ty, terms) :: env) := by
  intro found foundTy foundTerms lookup
  rw [List.lookup_cons] at lookup ⊢
  split at lookup
  · cases lookup
    exact ⟨value, rfl, carried⟩
  · exact known found foundTy foundTerms lookup

/-- Evaluation succeeds with a carried value when the conditions hold, and
fails otherwise. -/
def Agrees (hash : Hash) (inputs : Assignment) {ty : Ty} (result : Except String ty.Denote)
    (found : Found) : Prop :=
  match result with
  | .ok value => Carries hash inputs ty value found.1 ∧
      ∀ condition ∈ found.2, condition.Holds hash inputs
  | .error _ => ¬ ∀ condition ∈ found.2, condition.Holds hash inputs

theorem pack_as {ty : Ty} {value : ty.Denote} {carried : List Scalar}
    (known : words ty value = some carried) : (Value.pack ty value).as ty = some value := by
  cases ty <;> simp_all [words, Value.pack, Value.as]

/-- The values which the source hashes, in order. -/
private def collect (ctx : EvalContext) (values : EvalEnv) :
    List (Expr .native) → Except String (List Nat)
  | [] => .ok []
  | value :: rest =>
    match value.eval ctx values with
    | .error message => .error message
    | .ok field =>
      if field ≥ ctx.modulus then .error "noncanonical transient_hash Native input"
      else (collect ctx values rest).map (field :: ·)

private theorem collect_loop (ctx : EvalContext) (values : EvalEnv) (exprs : List (Expr .native))
    (before : List Nat) :
    (forIn exprs before fun value inputs => do
      let field ← value.eval ctx values
      if field >= ctx.modulus then throw "noncanonical transient_hash Native input"
      pure (ForInStep.yield (inputs ++ [field])) : Except String (List Nat)) =
      (collect ctx values exprs).map (before ++ ·) := by
  induction exprs generalizing before with
  | nil => simp [collect, Except.map, Pure.pure, Except.pure]
  | cons value rest ih =>
    rw [List.forIn_cons]
    cases evaluated : value.eval ctx values with
    | error => simp [collect, evaluated, Bind.bind, Except.bind, Except.map]
    | ok field =>
      by_cases wide : field ≥ ctx.modulus
      · simp [collect, evaluated, Bind.bind, Except.bind, Except.map, wide, throw, throwThe,
          MonadExceptOf.throw]
      · simp only [collect, evaluated, Bind.bind, Except.bind, wide, ite_false, Pure.pure,
          Except.pure]
        refine (ih (before ++ [field])).trans ?_
        cases collect ctx values rest <;> simp [Except.map]

theorem eval_transientHash (ctx : EvalContext) (values : EvalEnv) (exprs : List (Expr .native))
    (short : exprs.length ≤ transientHashInputLimit exprs) :
    (Expr.transientHash exprs).eval ctx values =
      match collect ctx values exprs with
      | .error message => .error message
      | .ok fields =>
        match ctx.transientHash fields with
        | .error message => .error message
        | .ok result =>
          if result ≥ ctx.modulus then .error "transient_hash oracle returned noncanonical value"
          else .ok result := by
  have loop := collect_loop ctx values exprs []
  have loop : _ = collect ctx values exprs :=
    loop.trans (by cases collect ctx values exprs <;> simp [Except.map])
  simp only [Expr.eval, gt_iff_lt, Nat.not_lt.mpr short, ite_false]
  change (Except.bind (forIn exprs [] _) _ : Except String Nat) = _
  rw [loop]
  cases collect ctx values exprs with
  | error => rfl
  | ok fields =>
    change (Except.bind (ctx.transientHash fields) _ : Except String Nat) = _
    dsimp only
    cases ctx.transientHash fields with
    | error => rfl
    | ok result =>
      simp only [Except.bind]
      split <;> rfl

private theorem agrees_ok {ty : Ty} {value : ty.Denote} {terms : List Term}
    {conditions : List Condition} (carried : Carries hash inputs ty value terms)
    (hold : ∀ condition ∈ conditions, condition.Holds hash inputs) :
    Agrees hash inputs (.ok value) (terms, conditions) := ⟨carried, hold⟩

private theorem carries_native {value : Nat} {term : Term}
    (carried : Carries hash inputs .native value [term]) :
    (term.value hash inputs).val = value := by
  simp only [Carries, words, Option.ite_none_right_eq_some, Option.some.injEq, List.map_cons,
    List.map_nil, List.cons.injEq, and_true] at carried
  rw [← carried.2, scalar_val carried.1]

private theorem carries_uint {maximum value : Nat} {term : Term}
    (carried : Carries hash inputs (.uint maximum) value [term]) :
    (term.value hash inputs).val = value ∧ value ≤ maximum := by
  simp only [Carries, words, Option.ite_none_right_eq_some, Option.some.injEq, List.map_cons,
    List.map_nil, List.cons.injEq, and_true] at carried
  rw [← carried.2, scalar_val carried.1.2.2]
  exact ⟨rfl, carried.1.2.1⟩

/-- A number which its term equals is carried at every type that admits it. -/
private theorem native_carries {value : Nat} {term : Term}
    (same : (term.value hash inputs).val = value) : Carries hash inputs .native value [term] := by
  subst same
  simp only [Carries, words, Fin.isLt, ite_true, List.map_cons, List.map_nil]
  exact congrArg (fun value => some [value]) (Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _)))

private theorem uint_carries {maximum value : Nat} {term : Term}
    (policy : maximum ≤ ScalarPolicy.maxUint) (bound : value ≤ maximum)
    (same : (term.value hash inputs).val = value) :
    Carries hash inputs (.uint maximum) value [term] := by
  subst same
  simp only [Carries, words, Fin.isLt, policy, bound, and_self, ite_true, List.map_cons,
    List.map_nil]
  exact congrArg (fun value => some [value]) (Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _)))

private theorem eval_ref {ctx : EvalContext} (modulus : ctx.modulus = Field.modulus)
    {values : EvalEnv} {name : String} {ty : Ty} {value : ty.Denote} {carried : List Scalar}
    (present : values.lookup name = some (Value.pack ty value))
    (known : words ty value = some carried) :
    (Expr.ref name : Expr ty).eval ctx values = .ok value := by
  simp only [Expr.eval, present, pack_as known, canonical_eq]
  cases ty <;> simp_all only [words, reduceCtorEq, Option.ite_none_right_eq_some,
    decide_true, Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false, beq_self_eq_true] <;>
    rfl

private theorem agrees_append {ty : Ty} {result : Except String ty.Denote} {terms : List Term}
    {first second : List Condition} (hold : ∀ condition ∈ first, condition.Holds hash inputs)
    (rest : Agrees hash inputs result (terms, second)) :
    Agrees hash inputs result (terms, first ++ second) := by
  unfold Agrees at rest ⊢
  cases result with
  | ok value => exact ⟨rest.1, List.forall_mem_append.mpr ⟨hold, rest.2⟩⟩
  | error => exact fun all => rest (List.forall_mem_append.mp all).2

private theorem agrees_refused {ty : Ty} {message : String} {terms : List Term}
    {first second : List Condition} (refused : ¬ ∀ condition ∈ first, condition.Holds hash inputs) :
    Agrees hash inputs (.error message : Except String ty.Denote) (terms, first ++ second) :=
  fun all => refused (List.forall_mem_append.mp all).1

/-- A cast keeps the term. It succeeds exactly when the added bound holds. -/
private theorem cast_agrees {ctx : EvalContext} (modulus : ctx.modulus = Field.modulus)
    {values : EvalEnv} {source target : Ty} {expression : Expr source} {value : source.Denote}
    {term : Term} {added : List Condition}
    (evaluated : expression.eval ctx values = .ok value)
    (carried : Carries hash inputs source value [term])
    (translated : castConditions source target term = some added) :
    Agrees hash inputs ((Expr.cast target expression).eval ctx values) ([term], added) := by
  have fits := (term.value hash inputs).isLt
  unfold castConditions at translated
  split at translated
  · cases translated
    have same := carries_native carried
    rw [ScalarNormalization.eval_cast_scalar ctx values expression .native .native value evaluated]
    simp only [ScalarNormalization.scalarCast, ScalarNormalization.number, ← same, modulus, fits,
      ite_true]
    exact agrees_ok (native_carries rfl) (by simp)
  · cases translated
    have same := (carries_uint carried).1
    rw [ScalarNormalization.eval_cast_scalar ctx values expression (.uint _) .native value
      evaluated]
    simp only [ScalarNormalization.scalarCast, ScalarNormalization.number, ← same, modulus, fits,
      ite_true]
    exact agrees_ok (native_carries rfl) (by simp)
  · next maximum =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at translated
    obtain ⟨policy, rfl⟩ := translated
    have same := carries_native carried
    rw [ScalarNormalization.eval_cast_scalar ctx values expression .native (.uint _) value
      evaluated]
    simp only [ScalarNormalization.scalarCast, ScalarNormalization.number, ← same, modulus, fits,
      policy, decide_true, Bool.true_and, Bool.and_true, decide_eq_true_eq]
    by_cases bound : (term.value hash inputs).val ≤ maximum
    · simp only [bound, ite_true]
      exact agrees_ok (uint_carries policy bound rfl) (by simpa [Condition.Holds] using bound)
    · simp only [bound, ite_false]
      simpa [Agrees, Condition.Holds] using bound
  · next found maximum =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at translated
    obtain ⟨policy, rfl⟩ := translated
    obtain ⟨same, narrow⟩ := carries_uint carried
    rw [ScalarNormalization.eval_cast_scalar ctx values expression (.uint _) (.uint _) value
      evaluated]
    simp only [ScalarNormalization.scalarCast, ScalarNormalization.number, ← same, modulus, fits,
      policy, decide_true, Bool.true_and, Bool.and_true, decide_eq_true_eq]
    by_cases bound : (term.value hash inputs).val ≤ maximum
    · simp only [bound, ite_true]
      refine agrees_ok (uint_carries policy bound rfl) ?_
      split
      · simp
      · simpa [Condition.Holds] using bound
    · have wide : ¬ found ≤ maximum := by omega
      simp only [bound, ite_false, wide]
      simpa [Agrees, Condition.Holds] using bound
  · contradiction

private theorem uadd_agrees {ctx : EvalContext} (modulus : ctx.modulus = Field.modulus)
    {values : EvalEnv} {m n : Nat} {left : Expr (.uint m)} {right : Expr (.uint n)}
    {leftTerm rightTerm : Term} {first second : List Condition}
    (policy : m + n ≤ ScalarPolicy.maxUint) (narrow : m + n < Field.modulus)
    (leftAgrees : Agrees hash inputs (left.eval ctx values) ([leftTerm], first))
    (rightAgrees : Agrees hash inputs (right.eval ctx values) ([rightTerm], second)) :
    Agrees hash inputs ((left.uadd right).eval ctx values)
      ([leftTerm.plus rightTerm], first ++ second) := by
  cases leftRan : left.eval ctx values with
  | error message =>
    rw [leftRan] at leftAgrees
    simp only [Expr.eval, leftRan, bind, Except.bind]
    exact agrees_refused leftAgrees
  | ok leftValue =>
    rw [leftRan] at leftAgrees
    refine agrees_append leftAgrees.2 ?_
    cases rightRan : right.eval ctx values with
    | error message =>
      rw [rightRan] at rightAgrees
      simp only [Expr.eval, leftRan, rightRan, bind, Except.bind]
      exact rightAgrees
    | ok rightValue =>
      rw [rightRan] at rightAgrees
      obtain ⟨leftSame, leftBound⟩ := carries_uint leftAgrees.1
      obtain ⟨rightSame, rightBound⟩ := carries_uint rightAgrees.1
      have bound : leftValue + rightValue ≤ m + n := Nat.add_le_add leftBound rightBound
      have fits : leftValue + rightValue < Field.modulus := Nat.lt_of_le_of_lt bound narrow
      have ran : (left.uadd right).eval ctx values = .ok (leftValue + rightValue) := by
        simp only [Expr.eval, leftRan, rightRan, bind, Except.bind]
        change ScalarNormalization.scalarCast ctx _ (.uint (m + n)) (leftValue + rightValue) = _
        simp [ScalarNormalization.scalarCast, policy, bound, modulus, fits]
      rw [ran]
      refine agrees_ok (uint_carries policy bound ?_) rightAgrees.2
      rw [Term.value_plus, leftSame, rightSame, scalar_val fits]

private theorem hash_agrees {ctx : EvalContext} (agreement : Agreement ctx hash)
    {values : EvalEnv} {expressions : List (Expr .native)} {terms : List Term}
    {conditions : List Condition}
    (short : expressions.length ≤ transientHashInputLimit expressions)
    (agrees : match collect ctx values expressions with
      | .ok fields => fields = terms.map (fun term => (term.value hash inputs).val) ∧
          ∀ condition ∈ conditions, condition.Holds hash inputs
      | .error _ => ¬ ∀ condition ∈ conditions, condition.Holds hash inputs) :
    Agrees hash inputs ((Expr.transientHash expressions).eval ctx values)
      ([.hash (.list terms)], conditions) := by
  rw [eval_transientHash ctx values expressions short]
  cases collected : collect ctx values expressions with
  | error message =>
    rw [collected] at agrees
    exact agrees
  | ok fields =>
    rw [collected] at agrees
    obtain ⟨rfl, hold⟩ := agrees
    have hashed := agreement.transientHash (terms.map (·.value hash inputs))
    rw [List.map_map] at hashed
    simp only [Function.comp_def] at hashed
    have fits := (hash (terms.map (·.value hash inputs))).isLt
    simp only [hashed, agreement.modulus, ge_iff_le, Nat.not_le.mpr fits, ite_false]
    exact agrees_ok (native_carries (by simp [Term.value])) hold

/-- A translated expression evaluates to the value its terms carry exactly when
its conditions hold. -/
theorem express_agrees {ctx : EvalContext} (agreement : Agreement ctx hash) {ty : Ty}
    (expression : Expr ty) {values : EvalEnv} {env : Environment} {found : Found}
    (known : Matches hash inputs values env) (translated : express env expression = some found) :
    Agrees hash inputs (expression.eval ctx values) found := by
  refine (express.mutual_induct
    (motive_1 := fun env {ty} expression => ∀ values found, Matches hash inputs values env →
      express env expression = some found →
      Agrees hash inputs (expression.eval ctx values) found)
    (motive_2 := fun env expressions => ∀ values found, Matches hash inputs values env →
      expressAll env expressions = some found →
      match collect ctx values expressions with
      | .ok fields => fields = found.1.map (fun term => (term.value hash inputs).val) ∧
          ∀ condition ∈ found.2, condition.Holds hash inputs
      | .error _ => ¬ ∀ condition ∈ found.2, condition.Holds hash inputs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 env expression values
      found known translated
  all_goals clear translated known found env values expression ty
  case refine_1 =>
    intro env value fits values found known translated
    simp only [express, fits, ite_true, Option.some.injEq] at translated
    subst translated
    simp only [Expr.eval, agreement.modulus, fits, ite_true]
    exact agrees_ok (by simp [Carries, words, fits, Term.value]) (by simp)
  case refine_3 =>
    intro env maximum value fits values found known translated
    simp only [express, fits, and_self, ite_true, Option.some.injEq] at translated
    subst translated
    simp only [Expr.eval, canonical_eq, agreement.modulus, fits, decide_true, Bool.and_true,
      ite_true]
    exact agrees_ok (by simp [Carries, words, fits, Term.value]) (by simp)
  case refine_5 =>
    intro env bytes values found known translated
    simp only [express, Option.map_eq_some_iff] at translated
    obtain ⟨carried, valid, rfl⟩ := translated
    have shape := valid
    simp only [words, Option.ite_none_right_eq_some, true_and] at shape
    simp only [Expr.eval, shape.1, beq_self_eq_true, Bool.and_true, ite_true]
    exact agrees_ok (by simp [Carries, valid, Function.comp_def, Term.value]) (by simp)
  case refine_6 =>
    intro env name ty terms lookup values found known translated
    simp only [express, lookup, ite_true, Option.some.injEq] at translated
    subst translated
    obtain ⟨value, present, carried⟩ := known name _ _ lookup
    rw [eval_ref agreement.modulus present carried]
    exact agrees_ok carried (by simp)
  case refine_9 =>
    intro env m n left right fits leftTerm first rightTerm second rightFound leftFound leftAgrees
      rightAgrees values found known translated
    simp only [express, fits, and_self, ite_true, leftFound, rightFound,
      Option.some.injEq] at translated
    subst translated
    exact uadd_agrees agreement.modulus fits.1 fits.2 (leftAgrees _ _ known leftFound)
      (rightAgrees _ _ known rightFound)
  case refine_12 =>
    intro env target source value term conditions valueFound agrees values found known translated
    simp only [express, valueFound, Option.map_eq_some_iff] at translated
    obtain ⟨added, casted, rfl⟩ := translated
    have agrees := agrees _ _ known valueFound
    cases ran : value.eval ctx values with
    | error message =>
      rw [ran] at agrees
      simp only [Expr.eval, ran, bind, Except.bind]
      split
      · exact agrees_refused agrees
      · exact agrees_refused agrees
    | ok result =>
      rw [ran] at agrees
      exact agrees_append agrees.2 (cast_agrees agreement.modulus ran agrees.1 casted)
  case refine_14 =>
    intro env ty source name value body terms first valueFound agrees bodyAgrees values found known
      translated
    simp only [express, valueFound, Option.map_eq_some_iff] at translated
    obtain ⟨⟨result, second⟩, bodyFound, rfl⟩ := translated
    have agrees := agrees _ _ known valueFound
    simp only [Expr.eval]
    cases ran : value.eval ctx values with
    | error message =>
      rw [ran] at agrees
      exact agrees_refused agrees
    | ok carried =>
      rw [ran] at agrees
      exact agrees_append agrees.2 (bodyAgrees _ _ (known.cons name agrees.1) bodyFound)
  case refine_16 | refine_17 =>
    intros
    simp only [express] at *
    simp only [Expr.eval]
    apply_assumption <;> assumption
  case refine_18 =>
    intro env expressions short agrees values found known translated
    simp only [express, short, ite_true, Option.map_eq_some_iff] at translated
    obtain ⟨⟨terms, conditions⟩, valuesFound, rfl⟩ := translated
    exact hash_agrees agreement short (agrees _ _ known valuesFound)
  case refine_21 =>
    intro env values found known translated
    cases translated
    simp [collect]
  case refine_22 =>
    intro env value rest term first terms second restFound valueFound head tail values found known
      translated
    simp only [expressAll, valueFound, restFound, Option.some.injEq] at translated
    subst translated
    have head := head _ _ known valueFound
    have tail := tail _ _ known restFound
    simp only [collect]
    cases evaluated : value.eval ctx values with
    | error message =>
      rw [evaluated] at head
      exact fun all => head (List.forall_mem_append.mp all).1
    | ok field =>
      rw [evaluated] at head
      obtain ⟨carried, hold⟩ := head
      have same := carries_native carried
      have fits := (term.value hash inputs).isLt
      simp only [agreement.modulus, ← same, ge_iff_le, Nat.not_le.mpr fits, ite_false]
      cases collected : collect ctx values rest with
      | error message =>
        rw [collected] at tail
        exact fun all => tail (List.forall_mem_append.mp all).2
      | ok fields =>
        rw [collected] at tail
        refine ⟨?_, List.forall_mem_append.mpr ⟨hold, tail.2⟩⟩
        simp [tail.1]
  case refine_20 =>
    intro env ty expression native uint bytes ref uadd cast letE copy disclose transient values
      found known translated
    cases expression
    all_goals first
      | (simp [express] at translated; done)
      | exact (native _ rfl HEq.rfl).elim
      | exact (uint _ _ rfl HEq.rfl).elim
      | exact (bytes _ rfl HEq.rfl).elim
      | exact (ref _ rfl).elim
      | exact (uadd _ _ _ _ rfl HEq.rfl).elim
      | exact (cast _ _ rfl).elim
      | exact (letE _ _ _ _ rfl).elim
      | exact (copy _ rfl).elim
      | exact (disclose _ _ rfl).elim
      | exact (transient _ rfl HEq.rfl).elim
  case refine_2 | refine_4 | refine_8 | refine_11 | refine_19 =>
    intros
    rename_i refused _ _ _ translated
    simp only [express, refused, ite_false, reduceCtorEq] at translated
  all_goals
    intros
    simp_all [express, expressAll]

end Noctium.Verification.CallExpression
