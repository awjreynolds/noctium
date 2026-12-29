import proofs.EffectCallPlan
import proofs.KernelTerms

/-! `checkAgreed` in a form that the kernel can evaluate for one file. The decimal reader of the
plan goes through a string iterator that the kernel cannot reduce. `spelled` equals it. -/
namespace Noctium.EffectCall

open Verification

/-- The number that a decimal text spells in its only canonical form. -/
def spelled (text : String) : Option Nat :=
  let value := Nat.ofDigitChars 10 text.toList 0
  if toString value == text then some value else none

theorem spelled_eq : ImpactDecimal.parseCanonical = spelled := by
  funext text
  have found {n : Nat} (same : toString n = text) :
      ImpactDecimal.parseCanonical text = some n ∧ spelled text = some n := by
    subst same
    refine ⟨ImpactDecimal.parseCanonical_toString n, ?_⟩
    simp [spelled]
  cases old : ImpactDecimal.parseCanonical text with
  | some n =>
    obtain ⟨m, _, kept⟩ := Option.bind_eq_some_iff.mp old
    split at kept <;> cases kept
    rename_i same
    exact (found (beq_iff_eq.mp same)).2.symm
  | none =>
    cases new : spelled text with
    | none => rfl
    | some n =>
      unfold spelled at new
      dsimp only at new
      split at new <;> cases new
      rename_i same
      rw [(found (beq_iff_eq.mp same)).1] at old
      cases old

kernel_copy spelling of checkAgreed using spelled_eq

end Noctium.EffectCall
