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

/-- One number for each byte list. The leading one keeps the length. -/
def codeOf (code : Nat) : List UInt8 → Nat
  | [] => code
  | byte :: rest => codeOf (code * 256 + byte.toNat) rest

private theorem codeOf_bounds (code : Nat) (bytes : List UInt8) :
    code * 256 ^ bytes.length ≤ codeOf code bytes ∧
      codeOf code bytes < (code + 1) * 256 ^ bytes.length := by
  induction bytes generalizing code with
  | nil => simp [codeOf]
  | cons byte rest ih =>
    obtain ⟨low, high⟩ := ih (code * 256 + byte.toNat)
    have small : byte.toNat < 256 := byte.toNat_lt
    rw [codeOf, List.length_cons, Nat.pow_succ', ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) low,
      Nat.lt_of_lt_of_le high (Nat.mul_le_mul_right _ (by omega))⟩

private theorem codeOf_inj {a b : List UInt8} {x y : Nat} (length : a.length = b.length)
    (same : codeOf x a = codeOf y b) : x = y ∧ a = b := by
  induction a generalizing b x y with
  | nil => cases b <;> first | exact ⟨same, rfl⟩ | cases length
  | cons p a ih =>
    cases b with
    | nil => cases length
    | cons q b =>
      obtain ⟨head, rfl⟩ := ih (Nat.succ.inj length) same
      have one : p.toNat < 256 := p.toNat_lt
      have two : q.toNat < 256 := q.toNat_lt
      have bytes : p.toNat = q.toNat := by omega
      exact ⟨by omega, by rw [UInt8.toNat_inj.mp bytes]⟩

private theorem codeOf_length {a b : List UInt8} (same : codeOf 1 a = codeOf 1 b) :
    a.length = b.length := by
  have reach {a b : List UInt8} (same : codeOf 1 a = codeOf 1 b) : ¬ a.length < b.length := by
    intro less
    have high := (codeOf_bounds 1 a).2
    have low := (codeOf_bounds 1 b).1
    have wide : 256 ^ (a.length + 1) ≤ 256 ^ b.length := Nat.pow_le_pow_right (by decide) less
    rw [Nat.pow_succ] at wide
    omega
  have one := reach same
  have two := reach same.symm
  omega

def textCode (text : String) : Nat := codeOf 1 text.toByteArray.data.toList

theorem textCode_iff (a b : String) : textCode a = textCode b ↔ a = b := by
  refine ⟨fun same => ?_, congrArg textCode⟩
  have bytes := (codeOf_inj (codeOf_length same) same).2
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp bytes))

/-- String equality through one comparison of numbers. -/
def sameText (a b : String) : Decidable (a = b) :=
  decidable_of_iff (textCode a = textCode b) (textCode_iff a b)

theorem sameText_eq : String.decEq = sameText := by
  funext a b
  exact Subsingleton.elim _ _

kernel_copy fast of check using sameText_eq keeping String.instOrd,
  Types.instDecidableEqCompositeType, Types.checkedExpansion, Types.CompositeType.fingerprint
kernel_copy fastPlan of checkAgreed using sameText_eq, spelled_eq keeping String.instOrd,
  Types.instDecidableEqCompositeType, Types.checkedExpansion, Types.CompositeType.fingerprint

end Noctium.EffectCall
