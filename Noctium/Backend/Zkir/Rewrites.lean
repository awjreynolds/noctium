import Noctium.Backend.Zkir.Checks
import Noctium.Zkir.Row.Print

namespace Noctium.Backend.Zkir

open Lean
open Noctium.Zkir (WrittenRow)

inductive Emitted where
  | row (row : WrittenRow)
  | refusal (message : String)
  deriving Repr, DecidableEq

def Emitted.write : Emitted → Json
  | .row written => written.write
  | .refusal message => instruction "noctium_invalid_lowering" [("message", toJson message)]

namespace RowRewrites

def key? : Emitted → Option (String × Nat)
  | .row (.bits operand bits) => do
    guard (operand.startsWith '%')
    guard (0 < bits && bits ≤ ScalarPolicy.maxBits)
    pure (operand, bits)
  | _ => none

def assertionOperand? : Emitted → Option String
  | .row (.assert operand) => do
    guard (operand.startsWith '%' && operand.length > 1 && operand.utf8ByteSize ≤ 1024)
    pure operand
  | _ => none

def comparison? : Emitted → Option ((String × String × Nat) × String)
  | .row (.lessThan left right width output) => some ((left, right, width), output)
  | _ => none

private structure Kept (α β : Type) [BEq α] [Hashable α] where
  seen : Std.HashMap α β := {}
  rows : Array Emitted := #[]

private def rangeStep (state : Kept String Nat) (row : Emitted) : Kept String Nat :=
  match key? row with
  | none => {state with rows := state.rows.push row}
  | some (operand, bits) =>
    if state.seen[operand]?.any (· ≤ bits) then state
    else ⟨state.seen.insert operand bits, state.rows.push row⟩

private def assertionStep (state : Kept String Unit) (row : Emitted) : Kept String Unit :=
  match assertionOperand? row with
  | none => {state with rows := state.rows.push row}
  | some operand =>
    if (state.seen[operand]?).isSome then state
    else ⟨state.seen.insert operand (), state.rows.push row⟩

private def comparisonStep (state : Kept (String × String × Nat) String) (row : Emitted) :
    Kept (String × String × Nat) String :=
  match comparison? row with
  | none => {state with rows := state.rows.push row}
  | some (key, output) =>
    match state.seen[key]? with
    | some first => {state with rows := state.rows.push (.row (.copy first output))}
    | none => ⟨state.seen.insert key output, state.rows.push row⟩

def removeWiderChecks (rows : Array Emitted) : Array Emitted :=
  (rows.foldl rangeStep {}).rows

def removeDuplicateAssertions (rows : Array Emitted) : Array Emitted :=
  (rows.foldl assertionStep {}).rows

def reuseComparisons (rows : Array Emitted) : Array Emitted :=
  (rows.foldl comparisonStep {}).rows

theorem key?_write (row : Emitted) : RangeDedup.key? row.write = key? row := by
  cases row with
  | refusal => rfl
  | row row => cases row with
    | input lane => cases lane <;> rfl
    | gate kind => cases kind <;> rfl
    | digest kind => cases kind <;> rfl
    | _ => rfl

theorem assertionOperand?_write (row : Emitted) :
    RangeDedup.assertionOperand? row.write = assertionOperand? row := by
  cases row with
  | refusal => rfl
  | row row => cases row with
    | input lane => cases lane <;> rfl
    | gate kind => cases kind <;> rfl
    | digest kind => cases kind <;> rfl
    | _ => rfl

theorem comparison?_write (row : Emitted) : RangeDedup.comparison? row.write = comparison? row := by
  cases row with
  | refusal => rfl
  | row row => cases row with
    | input lane => cases lane <;> rfl
    | gate kind => cases kind <;> rfl
    | digest kind => cases kind <;> rfl
    | _ => rfl

private theorem foldl_written {σ τ : Type} (written : σ → τ) (step : σ → Emitted → σ)
    (jsonStep : τ → Json → τ)
    (same : ∀ state row, written (step state row) = jsonStep (written state) row.write)
    (rows : Array Emitted) (state : σ) :
    written (rows.foldl step state) = (rows.map Emitted.write).foldl jsonStep (written state) := by
  rw [Array.foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
  induction rows.toList generalizing state with
  | nil => rfl
  | cons row rest ih => rw [List.foldl_cons, List.foldl_cons, ih, same]

theorem removeWiderChecks_write (rows : Array Emitted) :
    (removeWiderChecks rows).map Emitted.write = RangeDedup.run (rows.map Emitted.write) := by
  have folded := foldl_written
    (fun state : Kept String Nat =>
      (⟨state.seen, state.rows.map Emitted.write⟩ : RangeDedup.Widths))
    rangeStep RangeDedup.visit (fun state row => by
      unfold rangeStep RangeDedup.visit
      rw [key?_write]
      cases key? row with
      | none => simp
      | some found =>
        dsimp only
        split <;> simp) rows {}
  exact (congrArg RangeDedup.Widths.retained folded).trans (by simp [RangeDedup.run])

theorem removeDuplicateAssertions_write (rows : Array Emitted) :
    (removeDuplicateAssertions rows).map Emitted.write =
      RangeDedup.removeDuplicateAssertions (rows.map Emitted.write) := by
  have folded := foldl_written
    (fun state : Kept String Unit =>
      (⟨state.seen, state.rows.map Emitted.write⟩ : RangeDedup.AssertionState))
    assertionStep RangeDedup.assertionStep (fun state row => by
      unfold assertionStep RangeDedup.assertionStep
      rw [assertionOperand?_write]
      cases assertionOperand? row with
      | none => simp
      | some found =>
        dsimp only
        split <;> simp) rows {}
  exact (congrArg RangeDedup.AssertionState.retained folded).trans
    (by simp [RangeDedup.removeDuplicateAssertions])

theorem reuseComparisons_write (rows : Array Emitted) :
    (reuseComparisons rows).map Emitted.write =
      RangeDedup.reuseComparisons (rows.map Emitted.write) := by
  have folded := foldl_written
    (fun state : Kept (String × String × Nat) String =>
      (⟨state.seen, state.rows.map Emitted.write⟩ : RangeDedup.ComparisonState))
    comparisonStep RangeDedup.comparisonStep (fun state row => by
      unfold comparisonStep RangeDedup.comparisonStep
      rw [comparison?_write]
      cases comparison? row with
      | none => simp
      | some found =>
        dsimp only
        cases state.seen[found.1]? with
        | none => simp
        | some first =>
          simp only [Array.map_push]
          rfl) rows {}
  exact (congrArg RangeDedup.ComparisonState.retained folded).trans
    (by simp [RangeDedup.reuseComparisons])

end RowRewrites

def optimizedRows (rewrites : Rewrites) (rows : Array Emitted) : Array Emitted :=
  match rewrites with
  | .disabled => rows
  | .rangeAndAssertions =>
    RowRewrites.removeDuplicateAssertions (RowRewrites.removeWiderChecks rows)
  | .includingComparisons =>
    RowRewrites.removeDuplicateAssertions
      (RowRewrites.reuseComparisons (RowRewrites.removeWiderChecks rows))

theorem optimizedRows_write (rewrites : Rewrites) (rows : Array Emitted) :
    (optimizedRows rewrites rows).map Emitted.write =
      optimizedInstructions rewrites (rows.map Emitted.write) := by
  cases rewrites <;> simp only [optimizedRows, optimizedInstructions,
    RowRewrites.removeDuplicateAssertions_write, RowRewrites.reuseComparisons_write,
    RowRewrites.removeWiderChecks_write]

end Noctium.Backend.Zkir
