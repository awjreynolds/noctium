import Noctium.Verification.EntryValues

namespace Noctium.Verification.Entry

variable {ctx : EvalContext} {env : EvalEnv}

theorem known_here {ty : Ty} {name : String} {held : ty.Denote} (fits : Fits ctx ty held) :
    (Expr.ref (ty := ty) name).eval ctx ((name, Value.pack ty held) :: env) = .ok held := by
  have typed : (Value.pack ty held).as ty = some held := by
    cases ty with
    | native | bool | uint | jubjubScalar | jubjubPoint =>
      simp [Value.as, Value.pack]
    | bytes => simpa [Fits, SourceEffects.canonicalValue, Value.as, Value.pack] using fits
    | opaqueBytes | opaqueString => exact ite_eq_left fits
    | foreign kind =>
      cases kind <;> simp only [Value.as, Value.pack, beq_self_eq_true, Bool.true_and] <;>
        exact ite_eq_left fits
  have good : (!SourceEffects.canonicalValue ctx ty held) = false := by rw [fits]; rfl
  simp only [Expr.eval, List.lookup_cons_self, typed, canonical_eq]
  change (if (!SourceEffects.canonicalValue ctx ty held) = true then _ else _) = _
  rw [good]
  rfl

theorem known_there {ty : Ty} {name other : String} {held : Value} {value : ty.Denote}
    (apart : (name == other) = false)
    (known : (Expr.ref (ty := ty) name).eval ctx env = .ok value) :
    (Expr.ref (ty := ty) name).eval ctx ((other, held) :: env) = .ok value := by
  rwa [Expr.eval, List.lookup_cons, apart, ← Expr.eval]

theorem known_usub {m n x y : Nat} {left : Expr (.uint m)} {right : Expr (.uint n)}
    (first : left.eval ctx env = .ok x) (second : right.eval ctx env = .ok y) (enough : y ≤ x)
    (fits : Fits ctx (.uint m) (x - y)) : (Expr.usub left right).eval ctx env = .ok (x - y) := by
  rw [Expr.eval, first, second]
  change (if x < y then _ else _) = _
  rw [ite_eq_right (Nat.not_lt.mpr enough)]
  exact ite_eq_left (by simpa [and_assoc] using fits_uint.mp fits)

theorem known_sum {k m n x y : Nat} {left : Expr (.uint m)} {right : Expr (.uint n)}
    (first : left.eval ctx env = .ok x) (second : right.eval ctx env = .ok y)
    (wide : m + n ≤ ScalarPolicy.maxUint) (small : x + y ≤ m + n)
    (fits : Fits ctx (.uint k) (x + y)) :
    (Expr.cast (.uint k) (.uadd left right)).eval ctx env = .ok (x + y) := by
  have below := fits_uint.mp fits
  have sum : (Expr.uadd left right).eval ctx env = .ok (x + y) := by
    rw [Expr.eval, first, second]
    exact ite_eq_left (by simpa [and_assoc] using ⟨wide, small, below.2.2⟩)
  rw [Expr.eval, sum]
  change (if k ≤ ScalarPolicy.maxUint && x + y ≤ k && decide (x + y < ctx.modulus) then _
    else _) = _
  exact ite_eq_left (by simpa [and_assoc] using below)

macro "entry_known" : tactic => `(tactic|
  repeat first
    | assumption
    | (apply known_here
       first | rfl | assumption | (simp only [entry_fact, Nat.reduceLeDiff]; assumption))
    | (apply known_there; rfl))

end Noctium.Verification.Entry
