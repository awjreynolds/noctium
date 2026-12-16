import proofs.ConfidentialTokenMintProcessorWhole
import Noctium.Verification.RangeDedup

/-! Operational comparison reuse in the typed processor. The relation decoder
represents Copy as equality. Only a raw Copy allocates its destination here.
A regular equality assertion must still read both of its operands. -/
namespace OpenZeppelinPort.ConfidentialTokenMintProcessorComparison

open Noctium Noctium.Verification NativeRelation NativeRelationJson
open Noctium.Backend.RangeDedup
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorScalar
open ConfidentialTokenMintProcessorTyped ConfidentialTokenMintProcessorRun
open ConfidentialTokenMintProcessorWhole

def stepCopy (s : TypedState) (raw : Lean.Json) : Option TypedState := do
  let .ok "copy" := stringField raw "op" | none
  let .ok (.equal source (.reference dst)) := decodeInstruction raw | none
  let value ← readOperand s.scalar source
  putNative s dst value

theorem emitted_copy (s : TypedState) {src dst : String}
    (hs : validIdentifier src = Bool.true) (hd : validIdentifier dst = Bool.true) :
    stepCopy s (comparisonCopyJson src dst) =
      (s.scalar.memory src).bind (putNative s dst) := by
  have op : stringField (comparisonCopyJson src dst) "op" = .ok "copy" := rfl
  have decoded : decodeInstruction (comparisonCopyJson src dst) =
      .ok (.equal (.reference src) (.reference dst)) :=
    decodeInstruction_copyJson src dst hs hd
  unfold stepCopy
  rw [op, decoded]
  rfl

private theorem stable {s t : TypedState} (ext : TypedExtends s t)
    {x : Operand} {v : Scalar} (h : readOperand s.scalar x = some v) :
    readOperand t.scalar x = some v := by
  cases x with
  | immediate => exact h
  | reference n => exact ext.scalar n v h

def compareRow (a b : Operand) (width : Nat) (dst : String) : Row :=
  .scalar (.lessThan a b width dst)

private theorem compare_step (ctx : EvalContext) (s : TypedState)
    (a b : Operand) (width : Nat) (dst : String) :
    stepTyped ctx s (compareRow a b width dst) = (do
      let x ← readOperand s.scalar a
      let y ← readOperand s.scalar b
      if x.val < 2^width && y.val < 2^width then
        putNative s dst (bit (decide (x.val < y.val)))
      else none) := by
  cases ha : readOperand s.scalar a <;> cases hb : readOperand s.scalar b <;>
    simp [compareRow, stepTyped, step, putNative, ha, hb]
  split <;> rfl

theorem duplicate_step (ctx : EvalContext) {s t u : TypedState}
    {a b : Operand} {width : Nat} {src dst : String}
    (hs : validIdentifier src = Bool.true) (hd : validIdentifier dst = Bool.true)
    (first : stepTyped ctx s (compareRow a b width src) = some t)
    (later : TypedExtends t u) :
    stepTyped ctx u (compareRow a b width dst) =
      stepCopy u (comparisonCopyJson src dst) := by
  have ext := typed_extends_trans (stepTyped_extends first) later
  rw [compare_step] at first
  rcases Option.bind_eq_some_iff.mp first with ⟨x, hx, rest⟩
  rcases Option.bind_eq_some_iff.mp rest with ⟨y, hy, result⟩
  split at result
  next bounds =>
    unfold putNative at result
    rcases Option.bind_eq_some_iff.mp result with ⟨m, stored, same⟩
    cases same
    have found := later.scalar src _ (put_preserves_existing stored).2.1
    rw [compare_step, emitted_copy _ hs hd, found, stable ext hx, stable ext hy]
    simp only [Bind.bind, Option.bind, bounds, ite_true]
  next => cases result

private theorem run_append (ctx : EvalContext) (s : TypedState) (xs ys : List Row) :
    runTyped ctx s (xs ++ ys) = (runTyped ctx s xs).bind (fun t => runTyped ctx t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases h : stepTyped ctx s x <;> simp [runTyped, ih, h]

/-- Both programs return exactly the same optional final state. Prefix,
intervening rows and suffix are arbitrary, including rejecting histories. -/
theorem reuse_preserves_run (ctx : EvalContext) (s : TypedState)
    (pre between post : List Row) (a b : Operand) (width : Nat) {src dst : String}
    (hs : validIdentifier src = Bool.true) (hd : validIdentifier dst = Bool.true) :
    runFinished ctx s (pre ++ compareRow a b width src ::
      (between ++ compareRow a b width dst :: post)) = (do
      let start ← runTyped ctx s pre
      let t ← stepTyped ctx start (compareRow a b width src)
      let u ← runTyped ctx t between
      let v ← stepCopy u (comparisonCopyJson src dst)
      runFinished ctx v post) := by
  unfold runFinished
  rw [run_append]
  cases hp : runTyped ctx s pre with
  | none => rfl
  | some start =>
    simp only [Bind.bind, Option.bind, runTyped, run_append]
    cases ht : stepTyped ctx start (compareRow a b width src) with
    | none => rfl
    | some t =>
      simp only
      cases hu : runTyped ctx t between with
      | none => rfl
      | some u =>
        simp only
        rw [duplicate_step ctx hs hd ht (runTyped_extends hu)]
        cases stepCopy u (comparisonCopyJson src dst) <;> rfl

/-- Use the actual pass output and independently decoded operands. Both
comparisons come from a two-row input to the pass. The surrounding rows
model the rest of the execution, without assuming the pass rewrites them. -/
theorem emitted_pair_preserves_run (ctx : EvalContext) (s : TypedState)
    (pre between post : List Row) (first later : Lean.Json)
    (left right src dst : String) (width : Nat)
    (a b c d : Operand) (w v : Nat) (x y : String)
    (key₁ : comparison? first = some ((left, right, width), src))
    (key₂ : comparison? later = some ((left, right, width), dst))
    (row₁ : decodeInstruction first = .ok (.lessThan a b w x))
    (row₂ : decodeInstruction later = .ok (.lessThan c d v y)) :
    runFinished ctx s (pre ++ compareRow a b w x ::
      (between ++ compareRow c d v y :: post)) = (do
      let start ← runTyped ctx s pre
      let t ← stepTyped ctx start (compareRow a b w x)
      let u ← runTyped ctx t between
      let raw ← (reuseComparisons #[first, later])[1]?
      let z ← stepCopy u raw
      runFinished ctx z post) := by
  have hs := RangeDedup.comparison_decode_output_valid _ _ _ _ _ _ _ _ _ key₁ row₁
  have hd := RangeDedup.comparison_decode_output_valid _ _ _ _ _ _ _ _ _ key₂ row₂
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    RangeDedup.equalComparisonKeys_decode_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ key₁ key₂ row₁ row₂
  rw [reuseComparisons_pair _ _ _ _ _ key₁ key₂]
  exact reuse_preserves_run ctx s pre between post _ _ _ hs hd

theorem missing_source_rejected (s : TypedState) {src dst : String}
    (hs : validIdentifier src = Bool.true) (hd : validIdentifier dst = Bool.true)
    (missing : s.scalar.memory src = none) :
    stepCopy s (comparisonCopyJson src dst) = none := by
  rw [emitted_copy _ hs hd, missing]
  rfl

theorem occupied_destination_rejected (s : TypedState) {src dst : String}
    (hs : validIdentifier src = Bool.true) (hd : validIdentifier dst = Bool.true)
    {v : Scalar} (occupied : s.scalar.memory dst = some v) :
    stepCopy s (comparisonCopyJson src dst) = none := by
  rw [emitted_copy _ hs hd]
  cases s.scalar.memory src <;> simp [putNative, put, occupied]

private def exampleRow (a b : String) (width : Nat) (dst : String) : Lean.Json :=
  Lean.Json.mkObj [("op", .str "less_than"), ("a", .str a), ("b", .str b),
    ("bits", Lean.toJson width), ("output", .str dst)]

/-- Only the exact duplicate becomes a copy. The assertion on its result
executes with a populated destination, even after an intervening row. -/
def passControls (ctx : EvalContext) : _root_.Bool :=
    let first := exampleRow "%input_value" "%input_epoch" 8 "%first"
    let swapped := exampleRow "%input_epoch" "%input_value" 8 "%swapped"
    let narrow := exampleRow "%input_value" "%input_epoch" 4 "%narrow"
    let duplicate := exampleRow "%input_value" "%input_epoch" 8 "%duplicate"
    let emitted := reuseComparisons #[first, swapped, narrow, duplicate]
    emitted == #[first, swapped, narrow, comparisonCopyJson "%first" "%duplicate"] &&
      (do
        let s ← stepTyped ctx (ConfidentialTokenMintProcessorTyped.start zero one)
          (compareRow (.reference "%input_value") (.reference "%input_epoch") 8 "%first")
        let t ← stepTyped ctx s (.scalar (.bits (.reference "%input_epoch") 8))
        let raw ← emitted[3]?
        let u ← stepCopy t raw
        let v ← stepTyped ctx u (.scalar (.assert (.reference "%duplicate")))
        v.scalar.memory "%duplicate") == some one

#guard passControls ConfidentialTokenMintSupply.supplyContext

end OpenZeppelinPort.ConfidentialTokenMintProcessorComparison
