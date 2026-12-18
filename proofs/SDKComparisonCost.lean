import Noctium.Backend.Zkir

/-! Structural accounting for the production comparison reuse pass. One
recognized comparison survives per ordered pair of operands and bit width.
Each duplicate adds one copy. The additive bound concerns instruction prices
supplied by the caller. Synthesis rows, bytes, gas and time require separate
measurements. Semantic preservation uses the scalar decoder and hypotheses
in RangeDedupAcceptedEntrypoint, independently of this structural result. -/
namespace Noctium.SDKComparisonCost
open Lean Backend Backend.RangeDedup

abbrev Key := String × String × Nat

def keys (rows : Array Json) : List Key := comparisonKeys rows.toList

def copies (rows : Array Json) : Nat :=
  rows.toList.countP fun row => (row.getObjVal? "op" >>= Json.getStr?).toOption == some "copy"

def duplicates (rows : Array Json) : Nat := (keys rows).length - (keys rows).eraseDups.length

def cost (price : Json → Nat) (rows : Array Json) : Nat := (rows.toList.map price).sum

-- Name the compiler's private accumulator and transition directly. No copy of
-- the optimizer or extra assumptions enter the proof.
local macro:max "rd% " helper:ident : term =>
  return mkIdent (mkPrivateNameCore `Noctium.Backend.RangeDedup (`Noctium.Backend.RangeDedup ++ helper.getId))

private def seen (rows : Array Json) :=
  rd% ComparisonState.seen (rows.foldl (rd% comparisonStep) (rd% ComparisonState.mk {} #[]))

private theorem byPush (P : Array Json → Prop) (base : P #[])
    (step : ∀ (xs : Array Json) (x : Json), P xs → P (xs.push x))
    (rows : Array Json) : P rows := by
  suffices aux : ∀ xs : List Json, P xs.reverse.toArray by
    simpa using aux rows.toList.reverse
  intro xs
  induction xs with
  | nil => exact base
  | cons x xs ih => simpa using step _ x ih

private theorem keys_push (rows : Array Json) (row : Json) :
    keys (rows.push row) = keys rows ++ ((comparison? row).map Prod.fst).toList := by
  simp [keys, comparisonKeys, List.filterMap_cons, Option.toList]
  cases (comparison? row).map Prod.fst <;> rfl

private theorem seen_iff (rows : Array Json) :
    ∀ k : Key, (seen rows)[k]? = none ↔ k ∉ keys rows := by
  induction rows using byPush with
  | base => simp [seen, keys, comparisonKeys]
  | step rows row ih =>
    intro k
    rw [keys_push]
    unfold seen at *
    cases parsed : comparison? row with
    | none => simpa [rd% comparisonStep.eq_def, parsed] using ih k
    | some pair =>
      obtain ⟨key, output⟩ := pair
      cases cached : (seen rows)[key]? with
      | none =>
        unfold seen at cached
        by_cases same : key = k
        · subst k
          simp [rd% comparisonStep.eq_def, parsed, cached]
        · simp [rd% comparisonStep.eq_def, parsed, cached, Std.HashMap.getElem?_insert, same,
            Ne.symm same, ih]
      | some prior =>
        unfold seen at cached
        have member : key ∈ keys rows := by simpa [cached] using (ih key)
        by_cases same : key = k
        · subst k
          simp [rd% comparisonStep.eq_def, parsed, cached, member]
        · simp [rd% comparisonStep.eq_def, parsed, cached, Ne.symm same, ih]

theorem retained (rows : Array Json) :
    keys (reuseComparisons rows) = (keys rows).eraseDups := by
  induction rows using byPush with
  | base => rfl
  | step rows row ih =>
    rw [keys_push]
    cases parsed : comparison? row with
    | none =>
      have same : reuseComparisons (rows.push row) = (reuseComparisons rows).push row := by
        simp [reuseComparisons, rd% comparisonStep.eq_def, parsed]
      simp [same, keys_push, parsed, ih]
    | some pair =>
      obtain ⟨key, output⟩ := pair
      rw [List.eraseDups_append]
      cases cached : (seen rows)[key]? with
      | none =>
        have fresh := (seen_iff rows key).mp cached
        unfold seen at cached
        have same : reuseComparisons (rows.push row) = (reuseComparisons rows).push row := by
          simp [reuseComparisons, rd% comparisonStep.eq_def, parsed, cached]
        simp [same, keys_push, parsed, ih, List.removeAll, fresh,
          List.eraseDups_cons]
      | some first =>
        have member : key ∈ keys rows := by simpa [cached] using (seen_iff rows key)
        unfold seen at cached
        have replaced : reuseComparisons (rows.push row) =
            (reuseComparisons rows).push (comparisonCopyJson first output) := by
          simp [reuseComparisons, rd% comparisonStep.eq_def, parsed, cached]
        simp [replaced, keys_push, rd% comparisonCopy_no_key, ih, List.removeAll,
          member]

private theorem original_opcode {row : Json} {key : Key} {output : String}
    (recognized : comparison? row = some (key, output)) :
    (row.getObjVal? "op" >>= Json.getStr?).toOption = some "less_than" := by
  unfold comparison? at recognized
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp recognized
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨opcode, found, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, check, _⟩ := Option.bind_eq_some_iff.mp rest
  have eq : opcode = "less_than" := by
    simp [guard] at check
    assumption
  exact eq ▸ found

private theorem accounting (rows : Array Json) :
    (reuseComparisons rows).size = rows.size ∧
    (keys (reuseComparisons rows)).length ≤ (keys rows).length ∧
    copies (reuseComparisons rows) + (keys (reuseComparisons rows)).length =
      copies rows + (keys rows).length := by
  induction rows using byPush with
  | base => exact ⟨rfl, Nat.le_refl _, rfl⟩
  | step rows row ih =>
    rcases reuseComparisons_push rows row with same |
      ⟨_, _, key, first, output, _, recognized, replaced⟩
    · rw [same]
      simp only [keys_push, List.length_append, copies, Array.toList_push,
        List.countP_append, Array.size_push] at *
      omega
    · rw [replaced]
      have opcode := original_opcode recognized
      simp [copies] at ih
      simp [copies, keys_push, rd% comparisonCopy_no_key, recognized, opcode,
        rd% comparisonCopyJson_opcode]
      omega

/-- Every original copy still counts. Each additional copy corresponds to
one occurrence after the first for a recognized ordered comparison key. -/
theorem exact_counts (rows : Array Json) :
    (reuseComparisons rows).size = rows.size ∧
    (keys (reuseComparisons rows)).length + duplicates rows = (keys rows).length ∧
    copies (reuseComparisons rows) = copies rows + duplicates rows := by
  obtain ⟨size, bound, balance⟩ := accounting rows
  unfold duplicates
  rw [← retained]
  exact ⟨size, by omega, by omega⟩

/-- A lower bound on savings per substitution. Use zero for a nonincrease
guarantee. Unrelated instructions have arbitrary prices. -/
def Saves (price : Json → Nat) (discount : Nat) : Prop :=
  ∀ row key output, comparison? row = some (key, output) →
    ∀ first, price (comparisonCopyJson first output) + discount ≤ price row

private theorem balance (rows : Array Json) (price : Json → Nat) (discount : Nat)
    (prices : Saves price discount) :
    cost price (reuseComparisons rows) + (keys rows).length * discount ≤
      cost price rows + (keys (reuseComparisons rows)).length * discount := by
  induction rows using byPush with
  | base => exact Nat.le_refl _
  | step rows row ih =>
    rcases reuseComparisons_push rows row with same |
      ⟨_, _, key, first, output, _, recognized, replaced⟩
    · rw [same]
      simp only [cost, keys_push, Array.toList_push, List.length_append, Nat.add_mul,
        List.map_append, List.sum_append] at *
      omega
    · rw [replaced]
      have discountBound := prices row key output recognized first
      simp [cost, keys_push, recognized, rd% comparisonCopy_no_key, Nat.add_mul] at *
      omega

theorem cost_bound (rows : Array Json) (price : Json → Nat) (discount : Nat)
    (prices : Saves price discount) :
    cost price (reuseComparisons rows) + duplicates rows * discount ≤ cost price rows := by
  have bound := balance rows price discount prices
  rw [← (exact_counts rows).2.1, Nat.add_mul] at bound
  omega

theorem accepted (state : List StateDecl) (entry : Entrypoint) (base optimized : Json)
    (baseline : Zkir.lowerEntrypoint state entry .rangeAndAssertions = .ok base)
    (rewritten : Zkir.lowerEntrypoint state entry .includingComparisons = .ok optimized) :
    ∃ before after,
      Native.arrayField base "instructions" = .ok before ∧
      Native.arrayField optimized "instructions" = .ok after ∧
      after = reuseComparisons before ∧
      after.size = before.size ∧ keys after = (keys before).eraseDups ∧
      (keys after).length + duplicates before = (keys before).length ∧
      copies after = copies before + duplicates before ∧
      ∀ price discount, Saves price discount →
        cost price after + duplicates before * discount ≤ cost price before := by
  obtain ⟨_, _, rows, _, _, _, _, original, optimizedRows⟩ :=
    Zkir.lowerEntrypoint_comparison_instructions_reuse_range_instructions state entry
      base optimized baseline rewritten
  obtain ⟨size, counts, added⟩ := exact_counts rows
  exact ⟨rows, _, original, optimizedRows, rfl, size, retained rows, counts, added, cost_bound rows⟩

end Noctium.SDKComparisonCost
