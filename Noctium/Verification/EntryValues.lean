import Noctium.Verification.EntryRules

namespace Noctium.Verification.Entry
open SourceEffects (canonicalValue)

attribute [entry_fact] decide_eq_true_eq decide_eq_false_iff_not beq_iff_eq bne_iff_ne
  Bool.not_eq_true Bool.not_eq_false Bool.not_eq_true' Bool.not_eq_false' Bool.and_eq_true
  Bool.or_eq_true beq_eq_false_iff_ne bne_eq_false_iff_eq Bool.false_eq_true Bool.true_eq_false
  Bool.not_true Bool.not_false beq_true beq_false
  Bool.true_and Bool.and_true Bool.false_or Bool.or_false Bool.and_false Bool.false_and
  Bool.or_true Bool.true_or Bool.not_not Nat.not_lt Nat.not_le not_false_eq_true not_true_eq_false
  Decidable.not_not true_and and_true true_implies false_implies implies_true reduceCtorEq eq_self

deriving instance ReflBEq, LawfulBEq for Foreign.Curve
deriving instance ReflBEq, LawfulBEq for Foreign.Point
deriving instance ReflBEq, LawfulBEq for Foreign.Kind
deriving instance ReflBEq, LawfulBEq for Ty
deriving instance ReflBEq, LawfulBEq for Value

theorem bind_ok {α β : Type} {first : Except String α} {next : α → Except String β} {result : β} :
    (first >>= next) = .ok result ↔ ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

theorem pure_ok {α : Type} {value result : α} :
    (pure value : Except String α) = .ok result ↔ value = result := by
  simp [Pure.pure, Except.pure]

theorem lookup_update {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (key sought : α)
    (value : β) (entries : List (α × β)) : (updateAssoc key value entries).lookup sought =
      if sought = key then some value else entries.lookup sought := by
  by_cases same : sought = key
  · subst same
    simp [updateAssoc]
  · rw [updateAssoc, List.lookup_cons, beq_false_of_ne same, ite_eq_right same]
    dsimp only
    induction entries with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨found, held⟩ := row
      by_cases drop : found = key
      · subst drop
        simp [List.lookup_cons, beq_false_of_ne same, ih]
      · simp [List.lookup_cons, drop, ih]

theorem as_pack {ty : Ty} {raw : Value} {value : ty.Denote} (typed : raw.as ty = some value) :
    raw = Value.pack ty value := by
  unfold Value.as at typed
  split at typed <;>
    first
    | contradiction
    | (cases typed; rfl)
    | (split at typed <;> first | contradiction | skip
       rename_i shown
       cases typed
       first
        | rfl
        | (simp only [Bool.and_eq_true] at shown
           cases beq_iff_eq.mp shown.1
           rfl)
        | (cases beq_iff_eq.mp shown; rfl)
        | (simp only [Bool.and_eq_true] at shown
           cases beq_iff_eq.mp shown.1.1
           rfl))

theorem pack_same {ty : Ty} {left right : ty.Denote}
    (same : Value.pack ty left = Value.pack ty right) : left = right := by
  cases ty with
  | jubjubPoint => cases left; cases right; cases same; rfl
  | foreign kind => cases kind <;> (cases same; rfl)
  | _ => cases same; rfl

abbrev Fits (ctx : EvalContext) (ty : Ty) (value : ty.Denote) : Prop :=
  canonicalValue ctx ty value = true

@[entry_fact] theorem fits_uint {ctx : EvalContext} {maximum value : Nat} :
    canonicalValue ctx (.uint maximum) value = true ↔
      maximum ≤ ScalarPolicy.maxUint ∧ value ≤ maximum ∧ value < ctx.modulus := by
  simp [canonicalValue, and_assoc]

@[entry_fact] theorem largest : ScalarPolicy.maxUint =
    452312848583266388373324160190187140051835877600158453279131187530910662655 := by
  decide

@[entry_fact] theorem fits_native {ctx : EvalContext} {value : Nat} :
    canonicalValue ctx .native value = true ↔ value < ctx.modulus := by
  simp [canonicalValue]

@[entry_fact] theorem fits_bytes {ctx : EvalContext} {length : Nat} {value : List Nat} :
    canonicalValue ctx (.bytes length) value = true ↔
      value.length = length ∧ ∀ byte ∈ value, byte ≤ 255 := by
  simp [canonicalValue]

@[entry_fact] theorem fits_bool {ctx : EvalContext} {value : Bool} :
    canonicalValue ctx .bool value = true ↔ True := by
  simp [canonicalValue]

variable {ctx : EvalContext} {env : EvalEnv}

theorem ref_ok {ty : Ty} {name : String} {value : ty.Denote}
    (evaluated : (Expr.ref (ty := ty) name).eval ctx env = .ok value) :
    env.lookup name = some (Value.pack ty value) ∧ Fits ctx ty value := by
  cases found : env.lookup name with
  | none => simp [Expr.eval, found] at evaluated
  | some raw =>
    cases typed : raw.as ty with
    | none => simp [Expr.eval, found, typed] at evaluated
    | some held =>
      cases fits : canonicalValue ctx ty held with
      | false =>
        simp only [Expr.eval, found, typed, canonical_eq] at evaluated
        change (if (!canonicalValue ctx ty held) = true then _ else _) = _ at evaluated
        rw [fits] at evaluated
        cases evaluated
      | true =>
        simp only [Expr.eval, found, typed, canonical_eq] at evaluated
        change (if (!canonicalValue ctx ty held) = true then _ else _) = _ at evaluated
        rw [fits] at evaluated
        cases evaluated
        exact ⟨congrArg some (as_pack typed), fits⟩

theorem ref_here {ty : Ty} {name : String} {held value : ty.Denote}
    (evaluated : (Expr.ref (ty := ty) name).eval ctx ((name, Value.pack ty held) :: env) =
      .ok value) : held = value := by
  have found := (ref_ok evaluated).1
  rw [List.lookup_cons, beq_self_eq_true] at found
  exact pack_same (Option.some.inj found)

theorem ref_there {ty : Ty} {name other : String} {held : Value} {value : ty.Denote}
    (apart : (name == other) = false)
    (evaluated : (Expr.ref (ty := ty) name).eval ctx ((other, held) :: env) = .ok value) :
    (Expr.ref (ty := ty) name).eval ctx env = .ok value := by
  rwa [Expr.eval, List.lookup_cons, apart, ← Expr.eval] at evaluated

private theorem ranged {maximum number value : Nat} {bound : Prop} [Decidable bound]
    (ranged : (if maximum ≤ ScalarPolicy.maxUint && number ≤ maximum && decide bound
      then Except.ok number else Except.error "scalar conversion exceeds unsigned bound") =
        .ok value) : (maximum ≤ ScalarPolicy.maxUint ∧ number ≤ maximum ∧ bound) ∧
      number = value := by
  split at ranged <;> first | contradiction | skip
  rename_i shown
  simp only [Bool.and_eq_true, decide_eq_true_eq] at shown
  exact ⟨⟨shown.1.1, shown.1.2, shown.2⟩, Except.ok.inj ranged⟩

@[entry_rule] theorem value_native {number value : Nat}
    (evaluated : (Expr.native number).eval ctx env = .ok value) : number = value := by
  rw [Expr.eval] at evaluated
  split at evaluated <;> first | contradiction | exact Except.ok.inj evaluated

@[entry_rule] theorem value_bool {held value : Bool}
    (evaluated : (Expr.bool held).eval ctx env = .ok value) : held = value := by
  rw [Expr.eval] at evaluated
  exact Except.ok.inj evaluated

@[entry_rule] theorem value_uint {maximum number value : Nat}
    (evaluated : (Expr.uint maximum number).eval ctx env = .ok value) : number = value := by
  rw [Expr.eval] at evaluated
  split at evaluated <;> first | contradiction | exact Except.ok.inj evaluated

@[entry_rule] theorem value_bytes32Literal {bytes value : List Nat}
    (evaluated : (Expr.bytes32Literal bytes).eval ctx env = .ok value) : bytes = value := by
  rw [Expr.eval] at evaluated
  split at evaluated <;> first | contradiction | exact Except.ok.inj evaluated

@[entry_rule] theorem value_boolAnd {left right : Expr .bool} {value : Bool}
    (evaluated : (Expr.boolAnd left right).eval ctx env = .ok value) :
    ∃ x y, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧ (x && y) = value := by
  simpa only [Expr.eval, bind_ok, pure_ok, exists_and_left] using evaluated

@[entry_rule] theorem value_boolOr {left right : Expr .bool} {value : Bool}
    (evaluated : (Expr.boolOr left right).eval ctx env = .ok value) :
    ∃ x y, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧ (x || y) = value := by
  simpa only [Expr.eval, bind_ok, pure_ok, exists_and_left] using evaluated

@[entry_rule] theorem value_boolXor {left right : Expr .bool} {value : Bool}
    (evaluated : (Expr.boolXor left right).eval ctx env = .ok value) :
    ∃ x y, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧ (x != y) = value := by
  simpa only [Expr.eval, bind_ok, pure_ok, exists_and_left] using evaluated

@[entry_rule] theorem value_add {left right : Expr .native} {value : Nat}
    (evaluated : (Expr.add left right).eval ctx env = .ok value) :
    ∃ x y : Nat, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧
      (x + y) % ctx.modulus = value := by
  rw [Expr.eval] at evaluated
  split at evaluated <;> first | contradiction | skip
  simpa only [bind_ok, pure_ok, exists_and_left] using evaluated

@[entry_rule] theorem value_mul {left right : Expr .native} {value : Nat}
    (evaluated : (Expr.mul left right).eval ctx env = .ok value) :
    ∃ x y : Nat, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧
      (x * y) % ctx.modulus = value := by
  rw [Expr.eval] at evaluated
  split at evaluated <;> first | contradiction | skip
  simpa only [bind_ok, pure_ok, exists_and_left] using evaluated

@[entry_rule] theorem value_sub {left right : Expr .native} {value : Nat}
    (evaluated : (Expr.sub left right).eval ctx env = .ok value) :
    ∃ x y : Nat, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧
      (ctx.modulus + x - y) % ctx.modulus = value := by
  rw [Expr.eval] at evaluated
  split at evaluated <;> first | contradiction | skip
  simpa only [bind_ok, pure_ok, exists_and_left] using evaluated

@[entry_rule] theorem value_uadd {m n value : Nat} {left : Expr (.uint m)} {right : Expr (.uint n)}
    (evaluated : (Expr.uadd left right).eval ctx env = .ok value) :
    ∃ x y : Nat, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧ x + y = value := by
  rw [Expr.eval, bind_ok] at evaluated
  obtain ⟨x, first, evaluated⟩ := evaluated
  obtain ⟨y, second, evaluated⟩ := bind_ok.mp evaluated
  exact ⟨x, y, first, second, (ranged evaluated).2⟩

@[entry_rule] theorem value_umul {m n value : Nat} {left : Expr (.uint m)} {right : Expr (.uint n)}
    (evaluated : (Expr.umul left right).eval ctx env = .ok value) :
    ∃ x y : Nat, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧ x * y = value := by
  rw [Expr.eval, bind_ok] at evaluated
  obtain ⟨x, first, evaluated⟩ := evaluated
  obtain ⟨y, second, evaluated⟩ := bind_ok.mp evaluated
  exact ⟨x, y, first, second, (ranged evaluated).2⟩

@[entry_rule] theorem value_usub {m n value : Nat} {left : Expr (.uint m)} {right : Expr (.uint n)}
    (evaluated : (Expr.usub left right).eval ctx env = .ok value) :
    ∃ x y : Nat, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧ y ≤ x ∧
      Fits ctx (.uint m) (x - y) ∧ x - y = value := by
  rw [Expr.eval, bind_ok] at evaluated
  obtain ⟨x, first, evaluated⟩ := evaluated
  obtain ⟨y, second, evaluated⟩ := bind_ok.mp evaluated
  split at evaluated <;> first | contradiction | skip
  rename_i enough
  exact ⟨x, y, first, second, Nat.not_lt.mp enough,
    fits_uint.mpr (ranged evaluated).1, (ranged evaluated).2⟩

@[entry_rule] theorem value_cast_uint {m n value : Nat} {source : Expr (.uint m)}
    (evaluated : (Expr.cast (.uint n) source).eval ctx env = .ok value) :
    source.eval ctx env = .ok value ∧ Fits ctx (.uint n) value := by
  rw [Expr.eval] at evaluated
  obtain ⟨x, first, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨small, rfl⟩ := ranged evaluated
  exact ⟨first, fits_uint.mpr small⟩

@[entry_rule] theorem value_cast_native {n value : Nat} {source : Expr .native}
    (evaluated : (Expr.cast (.uint n) source).eval ctx env = .ok value) :
    source.eval ctx env = .ok value ∧ Fits ctx (.uint n) value := by
  rw [Expr.eval] at evaluated
  obtain ⟨x, first, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨small, rfl⟩ := ranged evaluated
  exact ⟨first, fits_uint.mpr small⟩

@[entry_rule] theorem value_cast_field {m value : Nat} {source : Expr (.uint m)}
    (evaluated : (Expr.cast .native source).eval ctx env = .ok value) :
    source.eval ctx env = .ok value := by
  rw [Expr.eval] at evaluated
  obtain ⟨x, first, evaluated⟩ := bind_ok.mp evaluated
  change (if x < ctx.modulus then Except.ok x else Except.error "noncanonical scalar conversion") =
    .ok value at evaluated
  split at evaluated <;> first | contradiction | (cases evaluated; exact first)

@[entry_rule] theorem value_ult {m n : Nat} {left : Expr (.uint m)} {right : Expr (.uint n)}
    {value : Bool} (evaluated : (Expr.ult left right).eval ctx env = .ok value) :
    ∃ x y : Nat, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧
      decide (x < y) = value := by
  rw [Expr.eval] at evaluated
  obtain ⟨x, first, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨y, second, evaluated⟩ := bind_ok.mp evaluated
  exact ⟨x, y, first, second, Except.ok.inj evaluated⟩

@[entry_rule] theorem value_eq_uint {m : Nat} {left right : Expr (.uint m)} {value : Bool}
    (evaluated : (Expr.eq left right).eval ctx env = .ok value) :
    ∃ x y : Nat, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧
      (x == y) = value := by
  rw [Expr.eval] at evaluated
  obtain ⟨x, first, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨y, second, evaluated⟩ := bind_ok.mp evaluated
  exact ⟨x, y, first, second, Except.ok.inj evaluated⟩

@[entry_rule] theorem value_eq_native {left right : Expr .native} {value : Bool}
    (evaluated : (Expr.eq left right).eval ctx env = .ok value) :
    ∃ x y : Nat, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧
      (x == y) = value := by
  rw [Expr.eval] at evaluated
  obtain ⟨x, first, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨y, second, evaluated⟩ := bind_ok.mp evaluated
  exact ⟨x, y, first, second, Except.ok.inj evaluated⟩

@[entry_rule] theorem value_eq_bool {left right : Expr .bool} {value : Bool}
    (evaluated : (Expr.eq left right).eval ctx env = .ok value) :
    ∃ x y : Bool, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧
      (x == y) = value := by
  rw [Expr.eval] at evaluated
  obtain ⟨x, first, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨y, second, evaluated⟩ := bind_ok.mp evaluated
  exact ⟨x, y, first, second, Except.ok.inj evaluated⟩

@[entry_rule] theorem value_select {ty : Ty} {condition : Expr .bool} {yes no : Expr ty}
    {value : ty.Denote} (evaluated : (Expr.select condition yes no).eval ctx env = .ok value) :
    ∃ chosen x y, condition.eval ctx env = .ok chosen ∧ yes.eval ctx env = .ok x ∧
      no.eval ctx env = .ok y ∧ (if chosen then x else y) = value := by
  simpa only [Expr.eval, bind_ok, pure_ok, exists_and_left] using evaluated

@[entry_rule] theorem value_letE {ty source : Ty} {name : String} {bound : Expr source}
    {body : Expr ty} {value : ty.Denote}
    (evaluated : (Expr.letE name bound body).eval ctx env = .ok value) :
    ∃ held, bound.eval ctx env = .ok held ∧
      body.eval ctx ((name, Value.pack source held) :: env) = .ok value := by
  simpa only [Expr.eval, bind_ok] using evaluated

@[entry_rule] theorem value_assertE {ty : Ty} {condition : Expr .bool} {body : Expr ty}
    {value : ty.Denote} (evaluated : (Expr.assertE condition body).eval ctx env = .ok value) :
    condition.eval ctx env = .ok true ∧ body.eval ctx env = .ok value := by
  rw [Expr.eval] at evaluated
  obtain ⟨held, first, evaluated⟩ := bind_ok.mp evaluated
  cases held with
  | false => cases evaluated
  | true => exact ⟨first, evaluated⟩

@[entry_rule] theorem value_copyValue {ty : Ty} {source : Expr ty} {value : ty.Denote}
    (evaluated : (Expr.copyValue source).eval ctx env = .ok value) :
    source.eval ctx env = .ok value := by
  rwa [Expr.eval] at evaluated

@[entry_rule] theorem value_disclose {ty : Ty} {span : SourceSpan} {source : Expr ty}
    {value : ty.Denote} (evaluated : (Expr.disclose span source).eval ctx env = .ok value) :
    source.eval ctx env = .ok value := by
  rwa [Expr.eval] at evaluated

end Noctium.Verification.Entry
