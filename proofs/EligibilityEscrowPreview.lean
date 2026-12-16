import Noctium.Verification.ImpactPreviewBinding

/-! A fully active call preserves operation boundaries across ledger preview.
The guaranteed and fallible partitions may split the ordered groups anywhere.
The serialized preview fixes the first statement field. -/

namespace Noctium.EligibilityEscrowPreview

open Verification NativeRelation
open ImpactCallPreview ImpactCallStatement ImpactNoopPreview ImpactStatementPayload

abbrev Groups := List (List Scalar)

def program (part : Option (Transcript (List Scalar))) : Groups :=
  (part.map Transcript.program).getD []

private theorem active_only (raw : List (PreviewEntry α))
    (active : ∀ marker ∈ rawActivity raw, marker = none) :
    coalesceNoops raw = (activeProjection raw).map PreviewEntry.active := by
  induction raw with
  | nil => rfl
  | cons first rest ih =>
    cases first with
    | active op =>
      have tail := ih (fun marker h => active marker (List.mem_cons_of_mem _ h))
      simp only [coalesceNoops, activeProjection, List.map_cons, tail]
    | noop n =>
      have impossible := active (some n) List.mem_cons_self
      contradiction

private theorem active_part {cost : ImpactPreviewGas.CostModel}
    {before : Option (Transcript (List Scalar))}
    {after : Option (Transcript (PreviewEntry (List Scalar)))} {used : List (Option Nat)}
    (matched : PartMatches cost before after used)
    (active : ∀ marker ∈ used, marker = none) :
    partitionEntries after = (program before).map PreviewEntry.active := by
  cases before <;> cases after <;> simp only [PartMatches] at matched
  · rfl
  · obtain ⟨raw, merged, order, markers⟩ := previewProgram_expansion matched.1
    rw [← markers] at active
    rw [active_only raw active, order] at merged
    exact merged

variable {cost : ImpactPreviewGas.CostModel}
  {before : CallTranscripts (List Scalar)}
  {after : CallTranscripts (PreviewEntry (List Scalar))}
  {groups : Groups}

/-- Every operation is consumed in its original partition, including a
zero-valued or empty group. No padding is inserted. -/
theorem preview_entries (previewed : previewCall cost before (List.replicate groups.length none) =
    some after) :
    partitionEntries after.guaranteed = (program before.guaranteed).map PreviewEntry.active ∧
    partitionEntries after.fallible = (program before.fallible).map PreviewEntry.active := by
  obtain ⟨left, right, split, first, last, _⟩ := previewCall_sound cost before _ previewed
  have active : ∀ marker ∈ left ++ right, marker = none := by
    rw [split]
    exact fun _ h => List.eq_of_mem_replicate h
  exact ⟨active_part first (fun m h => active m (List.mem_append_left _ h)),
    active_part last (fun m h => active m (List.mem_append_right _ h))⟩

private theorem active_payload (ops : Groups) :
    payload id (ops.map PreviewEntry.active) = ops.flatten := by
  induction ops with
  | nil => rfl
  | cons op rest ih => simp only [List.map_cons, payload, entryFields, ih, List.flatten_cons, id_eq]

theorem preview_payload
    (partitioned : program before.guaranteed ++ program before.fallible = groups)
    (previewed : previewCall cost before (List.replicate groups.length none) = some after) :
    payload id (partitionEntries after.guaranteed) ++
      payload id (partitionEntries after.fallible) = groups.flatten ∧
    (partitionEntries after.guaranteed).length + (partitionEntries after.fallible).length =
      groups.length := by
  obtain ⟨left, right⟩ := preview_entries previewed
  rw [left, right, active_payload, active_payload, ← partitioned, List.flatten_append,
    List.length_map, List.length_map, List.length_append]
  exact ⟨rfl, rfl⟩

/-- Bounding the total fields plus the group count suffices for any split,
even when an empty group counts as one operation toward the ledger cap. -/
theorem publicInputs_eq
    (partitioned : program before.guaranteed ++ program before.fallible = groups)
    (previewed : previewCall cost before (List.replicate groups.length none) = some after)
    (bound : 2 + groups.flatten.length + groups.length ≤ maxPublicInputs)
    (header : Header) :
    publicInputs id header after =
      some (header.bindingInput :: header.communicationsCommitment :: groups.flatten) := by
  obtain ⟨fields, count⟩ := preview_payload partitioned previewed
  have width := congrArg List.length fields
  rw [List.length_append, payload_length_eq_payloadWidth, payload_length_eq_payloadWidth] at width
  have admitted : publicInputsLength id after ≤ maxPublicInputs := by
    simp only [publicInputsLength]
    omega
  simp [publicInputs, admitted, fields]

/-- The binding field is recomputed from the accepted preview serialization.
The caller supplies the communication commitment for this operation. -/
theorem statement_eq {metadata : ImpactPreviewBinding.Metadata}
    {serialized : ImpactBindingInput.SerializedInputs}
    (partitioned : program before.guaranteed ++ program before.fallible = groups)
    (previewed : previewCall cost before (List.replicate groups.length none) = some after)
    (encoded : ImpactPreviewBinding.serialize metadata after = some serialized)
    (bound : 2 + groups.flatten.length + groups.length ≤ maxPublicInputs)
    (communication : Scalar) :
    (ImpactPreviewBinding.header metadata after communication).bind
      (fun header => publicInputs id header after) =
      some (ImpactBindingInput.bindingInput serialized :: communication :: groups.flatten) := by
  unfold ImpactPreviewBinding.header
  rw [encoded]
  exact publicInputs_eq partitioned previewed bound (Header.ofBindingInput serialized communication)

end Noctium.EligibilityEscrowPreview
