import proofs.ConfidentialTokenNativeLocate

namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation NativeRelationJson
open Zkir (Constraint Witness)
open Zkir.Constraint (Holds)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Constraint}

private theorem comparisons_mem {a : Operand} {limit width : Nat} {step : Constraint}
    (mem : step ∈ comparisons steps a limit width) : step ∈ steps ∧
      ∃ d, step = (.assert (.reference d)) ∧
        Constraint.lessThan a (.immediate (scalar limit)) width d ∈ steps := by
  obtain ⟨s, inside, found⟩ := List.mem_filterMap.mp mem
  obtain ⟨d, _, found⟩ := List.exists_of_findSome?_eq_some found
  dsimp only at found
  split at found <;> cases found
  rename_i both
  exact ⟨both.2, d, rfl, both.1 ▸ inside⟩

theorem limit_rows (defined : ∀ step ∈ steps, Defines ctx w step) {maximum : Nat}
    {a : Operand} {rows : List Constraint} (found : limitRows steps maximum a = some rows)
    (small : maximum ≤ ScalarPolicy.maxUint) :
    (∀ step ∈ rows, step ∈ steps) ∧
      ((∀ step ∈ rows, Holds ctx hash w step) ↔ (a.read w.native).val ≤ maximum) := by
  obtain ⟨_, range, found⟩ := Option.bind_eq_some_iff.mp found
  have range : Constraint.bits a (Nat.log2 maximum + 1) ∈ steps := by simpa [guard] using range
  split at found
  · rename_i power
    cases found
    refine ⟨by simpa using range, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    change (a.read w.native).val < _ ↔ _
    rw [← power]
    exact Nat.lt_succ_iff
  · obtain ⟨_, room, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, some_, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    have room : maximum + 1 < 2 ^ (Nat.log2 maximum + 1) := by simpa [guard] using room
    have some_ : comparisons steps a (maximum + 1) (Nat.log2 maximum + 1) ≠ [] := by
      simpa [guard] using some_
    refine ⟨List.forall_mem_cons.mpr ⟨range, fun _ mem => (comparisons_mem mem).1⟩, ?_⟩
    have fits : maximum + 1 < Field.modulus :=
      Nat.lt_of_le_of_lt (Nat.succ_le_succ small) (by decide)
    have bound : ((Operand.immediate (scalar (maximum + 1))).read w.native).val = maximum + 1 :=
      scalar_no_wrap _ fits
    have compared : (a.read w.native).val < 2 ^ (Nat.log2 maximum + 1) →
        ∀ step ∈ comparisons steps a (maximum + 1) (Nat.log2 maximum + 1),
          (Holds ctx hash w step ↔ (a.read w.native).val < maximum + 1) := by
      intro within step mem
      obtain ⟨_, d, rfl, at_⟩ := comparisons_mem mem
      have fixed := defined _ at_ _ (List.mem_cons_self ..)
      simp only [Has, bound] at fixed
      change w.native d ≠ zero ↔ _
      rw [fixed within room]
      by_cases below : (a.read w.native).val < maximum + 1
      · simp only [below, iff_true]
        decide
      · simp only [below, iff_false]
        decide
    rw [List.forall_mem_cons]
    change (a.read w.native).val < _ ∧ _ ↔ _
    constructor
    · rintro ⟨within, all⟩
      obtain ⟨step, mem⟩ := List.exists_mem_of_ne_nil _ some_
      exact Nat.le_of_lt_succ ((compared within step mem).mp (all step mem))
    · intro le
      have within : (a.read w.native).val < 2 ^ (Nat.log2 maximum + 1) := by omega
      exact ⟨within, fun step mem => (compared within step mem).mpr (Nat.lt_succ_of_le le)⟩

theorem limit_known (defined : ∀ step ∈ steps, Defines ctx w step) {maximum : Nat}
    {a : Operand} (small : maximum ≤ ScalarPolicy.maxUint)
    (within : (a.read w.native).val ≤ maximum) :
    ∀ step ∈ (limitRows steps maximum a).getD [], Holds ctx hash w step := by
  cases found : limitRows steps maximum a with
  | none => simp
  | some rows => exact (limit_rows defined found small).2.mpr within

theorem widening_known (defined : ∀ step ∈ steps, Defines ctx w step) {maximum : Nat}
    {a : Operand} (small : maximum ≤ ScalarPolicy.maxUint)
    (within : (a.read w.native).val ≤ maximum) :
    ∀ step ∈ wideningRows steps maximum a, Holds ctx hash w step := by
  unfold wideningRows
  cases found : limitRows steps maximum a with
  | some rows => exact (limit_rows defined found small).2.mpr within
  | none =>
    simp only [Option.getD]
    split
    · rename_i room
      intro step mem
      obtain ⟨_, d, rfl, at_⟩ := comparisons_mem mem
      have fixed := defined _ at_ _ (List.mem_cons_self ..)
      have fits : maximum + 1 < Field.modulus :=
        Nat.lt_of_le_of_lt (Nat.succ_le_succ small) (by decide)
      have bound : ((Operand.immediate (scalar (maximum + 1))).read w.native).val = maximum + 1 :=
        scalar_no_wrap _ fits
      simp only [Has, bound] at fixed
      change w.native d ≠ zero
      rw [fixed (Nat.lt_trans (Nat.lt_succ_of_le within) room) room]
      simp only [Nat.lt_succ_of_le within]
      decide
    · simp

end OpenZeppelinPort.ConfidentialTokenNative
