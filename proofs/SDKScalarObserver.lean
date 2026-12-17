import proofs.SDKScalarOperation

namespace Noctium.SDKScalarVerification

/-- A caller sees whether execution succeeded and, on success, receives
the public result and single-cell ledger. Error details remain hidden. -/
def callerView (ctx : EvalContext) (r : Request) (old : Fin 256) :=
  (subject.entry.run ctx r.env (ledger old)).toOption

theorem caller_success (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) (valid : r.valid) :
    callerView ctx r old = some ([("result", Value.uint 255 r.expected.val)], ledger r.expected) := by
  unfold callerView
  rw [(accepted ctx modulus r old _ _).mpr ⟨valid, rfl, rfl⟩]
  rfl

theorem caller_failure (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) (invalid : ¬r.valid) :
    callerView ctx r old = none := by
  unfold callerView
  cases result : subject.entry.run ctx r.env (ledger old) with
  | error => rfl
  | ok resultPair =>
    obtain ⟨out, after⟩ := resultPair
    exact False.elim (invalid ((accepted ctx modulus r old out after).mp result).1)

/-- The extra observation beyond public input is precisely the joint
validity of the five callbacks. No equality of private seeds is required. -/
theorem caller_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (l r : Request) (old : Fin 256) (same : l.expected = r.expected) :
    callerView ctx l old = callerView ctx r old ↔ (l.valid ↔ r.valid) := by
  by_cases a : l.valid <;> by_cases b : r.valid <;>
    simp [caller_success, caller_failure, modulus, a, b, same]

open Lean Verification NativeRelation SDKScalarImpact

/-- Exact correspondence to acceptance in the checked native model.
Neither a settlement signal nor the prover transcript is observed here. -/
theorem native_signal (raw call : Json) (matched : Matches raw)
    (checked : SDKScalarRelation.checked call = Bool.true) (hash : Hash)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) (r : Request) (old : Fin 256) :
    (callerView ctx r old).isSome = Bool.true ↔
      ∃ given proposed after, Accepted raw call hash (embed r.expected) (embed old)
        (embed given) (embed proposed) r.privateFields after := by
  constructor
  · intro visible
    by_cases valid : r.valid
    · exact ⟨_, _, _, (native_iff raw call matched checked hash r old _ _ _).mpr
        ⟨valid, rfl, rfl, rfl⟩⟩
    · rw [caller_failure ctx modulus r old valid] at visible
      cases visible
  · rintro ⟨given, proposed, after, native⟩
    have valid := ((native_iff raw call matched checked hash r old given proposed after).mp native).1
    rw [caller_success ctx modulus r old valid]
    rfl

/-- The lookup value changes the success signal even at equal seed and
public input. An unconditional all-outcome privacy claim would be false. -/
theorem changed_lookup_visible (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (old : Fin 256) :
    callerView ctx ⟨14, 3, 1, 1, 14, 1, 14⟩ old ≠
      callerView ctx ⟨14, 3, 1, 1, 14, 1, 13⟩ old := by
  rw [Ne, caller_iff ctx modulus ⟨14, 3, 1, 1, 14, 1, 14⟩ ⟨14, 3, 1, 1, 14, 1, 13⟩ old rfl]
  unfold Request.valid
  decide

run_cmd do
  for root in [``caller_iff, ``native_signal, ``changed_lookup_visible] do
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

end Noctium.SDKScalarVerification
