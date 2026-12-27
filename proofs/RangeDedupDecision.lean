import Noctium.Backend.RangeDedup

namespace Noctium.Verification.RangeDedupDecision

open Lean Noctium.Backend.RangeDedup

-- Name the production fold declarations directly. The mint case checker
-- pins the backend source, so this proof lives in a separate module.
local macro:max "rd% " helper:ident : term =>
  return mkIdent (mkPrivateNameCore `Noctium.Backend.RangeDedup
    (`Noctium.Backend.RangeDedup ++ helper.getId))

private abbrev emptyState : rd% State := rd% State.mk {} #[]

private theorem widthCovered_step (state : rd% State) (item : Json) (name : String) (wide : Nat) :
    ((rd% State.widths (rd% step state item))[name]?.any (· ≤ wide) = true) ↔
      (rd% State.widths state)[name]?.any (· ≤ wide) = true ∨
        ∃ narrow, key? item = some (name, narrow) ∧ narrow ≤ wide := by
  cases parsed : key? item with
  | none => simp [rd% step.eq_def, parsed]
  | some entry =>
    obtain ⟨operand, bits⟩ := entry
    by_cases same : operand = name
    · subst operand
      cases cached : (rd% State.widths state)[name]? with
      | none => simp [rd% step.eq_def, parsed, cached]
      | some narrow =>
        by_cases covered : narrow ≤ bits
        · have implied (bound : bits ≤ wide) : narrow ≤ wide := Nat.le_trans covered bound
          simpa [rd% step.eq_def, parsed, cached, covered] using implied
        · have implied (bound : narrow ≤ wide) : bits ≤ wide := by omega
          simpa [rd% step.eq_def, parsed, cached, covered] using implied
    · simp only [rd% step.eq_def, parsed]
      split <;> simp [Std.HashMap.getElem?_insert, same]

private theorem widthCovered_fold (items : List Json) (state : rd% State) (name : String)
    (wide : Nat) :
    ((rd% State.widths (items.foldl rd% step state))[name]?.any (· ≤ wide) = true) ↔
      (rd% State.widths state)[name]?.any (· ≤ wide) = true ∨
        ∃ item ∈ items, ∃ narrow, key? item = some (name, narrow) ∧ narrow ≤ wide := by
  induction items generalizing state with
  | nil => simp
  | cons item rest ih =>
    rw [List.foldl_cons, ih, widthCovered_step]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_assoc

/-- The pass drops an appended row exactly when that row has a recognized
unconditional range key and an earlier input row bounds the same SSA operand
at an equal or narrower width. -/
theorem run_push_drops_iff (prior : Array Json) (item : Json) :
    run (prior.push item) = run prior ↔
      ∃ earlier ∈ prior.toList, ∃ name narrow wide,
        key? earlier = some (name, narrow) ∧ key? item = some (name, wide) ∧
          narrow ≤ wide := by
  cases parsed : key? item with
  | none =>
    simp [run, rd% step.eq_def, parsed]
  | some entry =>
    obtain ⟨name, wide⟩ := entry
    have coverage :
        (rd% State.widths (prior.foldl rd% step emptyState))[name]?.any (· ≤ wide) = true ↔
          ∃ earlier ∈ prior.toList, ∃ narrow,
            key? earlier = some (name, narrow) ∧ narrow ≤ wide := by
      simpa [Array.foldl_toList] using widthCovered_fold prior.toList emptyState name wide
    have drop : run (prior.push item) = run prior ↔
        (rd% State.widths (prior.foldl rd% step emptyState))[name]?.any (· ≤ wide) = true := by
      simp [run, rd% step.eq_def, parsed, apply_ite]
    rw [drop, coverage]
    constructor
    · rintro ⟨earlier, member, narrow, first, bound⟩
      exact ⟨earlier, member, name, narrow, wide, first, rfl, bound⟩
    · rintro ⟨earlier, member, operand, narrow, width, first, last, bound⟩
      cases last
      exact ⟨earlier, member, narrow, first, bound⟩

private def rangeRow (operand : String) (width : Nat) : Json :=
  Json.mkObj [("op", toJson "constrain_bits"), ("val", toJson operand), ("bits", toJson width)]

#guard
  let narrow := rangeRow "%x" 8
  let wide := rangeRow "%x" 16
  run #[narrow, wide] == #[narrow] &&
    run #[wide, narrow] == #[wide, narrow] &&
    run #[narrow, rangeRow "%y" 16] == #[narrow, rangeRow "%y" 16]

theorem guarded_range_retained (prior : Array Json) (operand condition : String) (width : Nat) :
    let guarded := Json.mkObj [
      ("op", toJson "constrain_bits"), ("val", toJson operand), ("bits", toJson width),
      ("guard", toJson condition)]
    run (prior.push guarded) = (run prior).push guarded := by
  intro guarded
  have unrecognized : key? guarded = none := by rfl
  simp [run, rd% step.eq_def, unrecognized]

#guard
  let guarded := Json.mkObj [
    ("op", toJson "constrain_bits"), ("val", toJson "%x"), ("bits", toJson (8 : Nat)),
    ("guard", toJson "%guard")]
  let wide := rangeRow "%x" 16
  let zeroWidth := rangeRow "%x" 0
  run #[guarded, wide, guarded] == #[guarded, wide, guarded] &&
    run #[zeroWidth, wide] == #[zeroWidth, wide]

end Noctium.Verification.RangeDedupDecision

#print axioms Noctium.Verification.RangeDedupDecision.run_push_drops_iff
#print axioms Noctium.Verification.RangeDedupDecision.guarded_range_retained
