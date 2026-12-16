import proofs.ConfidentialTokenMintProcessorComparison

/-! Lift the single replacement proof to the production comparison pass.
All source comparisons recognized by the optimizer must decode. Other
non-Copy rows use the same typed decoder in both executions. -/
namespace OpenZeppelinPort.ConfidentialTokenMintProcessorComparison

open Lean (Json)
open Noctium Noctium.Verification NativeRelation NativeRelationJson
open Noctium.Backend.RangeDedup
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorTyped
open ConfidentialTokenMintProcessorWhole

variable (ctx : EvalContext) (other : Json → Option Row)

def rawStep (s : TypedState) (j : Json) : Option TypedState :=
  match comparison? j with
  | some _ => do
    let .ok (.lessThan a b w x) := decodeInstruction j | none
    stepTyped ctx s (compareRow a b w x)
  | none =>
    match stringField j "op" with
    | .ok "copy" => stepCopy s j
    | _ => (other j).bind (stepTyped ctx s)

def runRaw (s : TypedState) : List Json → Option TypedState
  | [] => some s
  | j :: rest => (rawStep ctx other s j).bind fun t => runRaw t rest

private theorem raw_extends {s t : TypedState} {j : Json}
    (h : rawStep ctx other s j = some t) : TypedExtends s t := by
  unfold rawStep at h
  split at h
  · split at h <;> try contradiction
    exact stepTyped_extends h
  · split at h
    · unfold stepCopy at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      rcases Option.bind_eq_some_iff.mp h with ⟨_, _, stored⟩
      exact putNative_extends stored
    · rcases Option.bind_eq_some_iff.mp h with ⟨_, _, row⟩
      exact stepTyped_extends row

private theorem raw_run_extends {s t : TypedState} {rows : List Json}
    (h : runRaw ctx other s rows = some t) : TypedExtends s t := by
  induction rows generalizing s with
  | nil => cases h; exact typed_extends_refl _
  | cons j rest ih =>
    rcases Option.bind_eq_some_iff.mp h with ⟨_, head, tail⟩
    exact typed_extends_trans (raw_extends ctx other head) (ih tail)

private theorem raw_append (s : TypedState) (xs ys : List Json) :
    runRaw ctx other s (xs ++ ys) =
      (runRaw ctx other s xs).bind (fun t => runRaw ctx other t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons j xs ih => cases h : rawStep ctx other s j <;> simp [runRaw, ih, h]

def ComparisonsDecode (rows : List Json) : Prop :=
  ∀ j ∈ rows, ∀ key outName, comparison? j = some (key, outName) →
    ∃ a b w x, decodeInstruction j = .ok (.lessThan a b w x)

def checkComparisons (rows : List Json) : _root_.Bool :=
  rows.all fun j =>
    match comparison? j with
    | none => Bool.true
    | some _ => match decodeInstruction j with
      | .ok (.lessThan ..) => Bool.true
      | _ => Bool.false

theorem checkComparisons_sound {rows : List Json}
    (accepted : checkComparisons rows = Bool.true) : ComparisonsDecode rows := by
  intro j mem key dst parsed
  have checked := List.all_eq_true.mp accepted j mem
  simp only [parsed] at checked
  split at checked
  · exact ⟨_, _, _, _, by assumption⟩
  · contradiction

private theorem raw_duplicate {s u : TypedState} {prior : List Json} {earlier later : Json}
    {key : String × String × Nat} {src dst : String}
    (ok : ComparisonsDecode (prior ++ [later]))
    (ran : runRaw ctx other s prior = some u)
    (mem : earlier ∈ prior)
    (k₁ : comparison? earlier = some (key, src))
    (k₂ : comparison? later = some (key, dst)) :
    rawStep ctx other u (comparisonCopyJson src dst) = rawStep ctx other u later := by
  obtain ⟨left, right, width⟩ := key
  obtain ⟨a,b,w,x,r₁⟩ := ok earlier (List.mem_append_left _ mem) _ _ k₁
  obtain ⟨c,d,v,y,r₂⟩ := ok later (by simp) _ _ k₂
  have hs := RangeDedup.comparison_decode_output_valid _ _ _ _ _ _ _ _ _ k₁ r₁
  have hd := RangeDedup.comparison_decode_output_valid _ _ _ _ _ _ _ _ _ k₂ r₂
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    RangeDedup.equalComparisonKeys_decode_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k₁ k₂ r₁ r₂
  obtain ⟨pre, between, rfl⟩ := List.append_of_mem mem
  rw [raw_append] at ran
  rcases Option.bind_eq_some_iff.mp ran with ⟨start, _, rest⟩
  rcases Option.bind_eq_some_iff.mp rest with ⟨t, head, tail⟩
  simp only [rawStep, k₁, r₁] at head
  have copy : comparison? (comparisonCopyJson x y) = none := rfl
  have op : stringField (comparisonCopyJson x y) "op" = .ok "copy" := rfl
  simp only [rawStep, copy, op, k₂, r₂]
  exact (duplicate_step ctx hs hd head (raw_run_extends ctx other tail)).symm

theorem reuse_preserves_array (s : TypedState) (source : Array Json)
    (ok : ComparisonsDecode source.toList) :
    runRaw ctx other s (reuseComparisons source).toList = runRaw ctx other s source.toList := by
  suffices aux : ∀ rows : List Json, ComparisonsDecode rows.reverse →
      runRaw ctx other s (reuseComparisons rows.reverse.toArray).toList =
        runRaw ctx other s rows.reverse by
    simpa using aux source.toList.reverse (by simpa using ok)
  intro rows
  induction rows with
  | nil => intro; rfl
  | cons j rest ih =>
    rw [List.reverse_cons]
    intro valid
    have prev := ih (fun item mem => valid item (List.mem_append_left _ mem))
    have push : (rest.reverse ++ [j]).toArray = rest.reverse.toArray.push j := by
      apply Array.toList_inj.mp
      simp
    rw [push]
    rcases reuseComparisons_push rest.reverse.toArray j with same | changed
    · rw [same, Array.toList_push, raw_append, raw_append, prev]
    · obtain ⟨earlier, mem, key, src, dst, k₁, k₂, changed⟩ := changed
      rw [changed, Array.toList_push, raw_append, raw_append, prev]
      cases ran : runRaw ctx other s rest.reverse with
      | none => rfl
      | some u =>
        simp only [Option.bind, runRaw]
        rw [raw_duplicate ctx other valid ran (by simpa using mem) k₁ k₂]

end OpenZeppelinPort.ConfidentialTokenMintProcessorComparison
