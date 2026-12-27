import Noctium.Verification.ScalarGuardedReadAdmission
import Noctium.Verification.GenericStateCheckedReadDecode

namespace Noctium.Verification.GenericStateReadAliasLookup
open Backend.Native GenericStateCircuitParts

private theorem bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem except_bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    Except.bind first next = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Except.bind]

private theorem read_alias_lookup (bindings : List (String × Ty))
    (binding : String × Ty) (member : binding ∈ bindings) :
    (bindings.map fun (name, _) => (name, Term.input ("%input_" ++ name))).lookup
      binding.1 = some (.input ("%input_" ++ binding.1)) := by
  induction bindings with
  | nil => cases member
  | cons head rest ih =>
    by_cases same : binding.1 = head.1
    · simp [same]
    · have different : (binding.1 == head.1) = false := by simp [same]
      have present : binding ∈ rest := by
        rcases List.mem_cons.mp member with equal | present
        · exact False.elim (same (congrArg Prod.fst equal))
        · exact present
      simp only [List.map_cons, List.lookup_cons, different]
      exact ih present

private theorem lookup_none_of_names_absent (items : List (String × α))
    (name : String) (absent : name ∉ items.map Prod.fst) :
    items.lookup name = none := by
  apply List.lookup_eq_none_iff.mpr
  intro pair member
  have different : name ≠ pair.1 := by
    intro equal
    exact absent (List.mem_map.mpr ⟨pair, member, equal.symm⟩)
  simp [different]

/-- Normalizing fresh output aliases does not replace an existing read alias. -/
theorem outputFold_preserves_lookup (outputs : List Output)
    (before after : OutputFrame) (name : String)
    (fresh : ∀ output ∈ outputs, name ≠ output.name)
    (accepted : outputFold before outputs = .ok after) :
    after.1.lookup name = before.1.lookup name := by
  induction outputs generalizing before with
  | nil =>
    change Except.ok before = .ok after at accepted
    cases accepted
    rfl
  | cons output rest ih =>
    rw [outputFold_cons] at accepted
    simp only [except_bind_ok] at accepted
    obtain ⟨middle, first, later⟩ := accepted
    have suffix := ih middle (fun item member => fresh item (by simp [member])) later
    rw [suffix]
    unfold appendOutput at first
    simp only [bind_ok] at first
    obtain ⟨result, _, equal⟩ := first
    cases equal
    have different : (name == output.name) = false := by
      simp [fresh output (by simp)]
    simp only [List.lookup_cons, different]

/-- The accepted production output fold retains each actual ledger read as
its exact native input term. This follows from actual source name freshness. -/
theorem normalized_read_alias_lookup (state : List StateDecl) (ep : Entrypoint)
    (plan : Backend.Impact.Plan) (frame : OutputFrame)
    (lowered : Backend.Impact.lower state ep = .ok plan)
    (effects : ∀ effect ∈ ep.effects, ScalarGuardedPlanAdmission.ScalarEffect state effect)
    (normalized : normalizeOutputs (entrypointSeedAliases ep plan) ep.circuit.outputs = .ok frame) :
    ∀ read ∈ plan.reads.drop (Backend.Impact.publicInputReadCount ep.circuit.inputs),
      frame.1.lookup read.name = some (.input ("%input_" ++ read.name)) := by
  obtain ⟨admitted, fresh, _⟩ :=
    ScalarGuardedReadAdmission.lower_read_admission state ep plan lowered effects
  intro read member
  have absent := fresh read member
  have unchanged := outputFold_preserves_lookup ep.circuit.outputs
    (entrypointSeedAliases ep plan, [], []) frame read.name
    (by
      intro output present equal
      apply absent
      exact List.mem_append_right _ (List.mem_map.mpr ⟨output, present, equal.symm⟩))
    normalized
  rw [unchanged]
  simp only [entrypointSeedAliases, List.lookup_append]
  have inputAbsent :
      (ep.circuit.inputs.map (fun input =>
        (input.name, if ep.callInputs.contains input.name then
          Input.callArgumentTerm input else Input.sourceTerm input))).lookup read.name = none := by
    apply lookup_none_of_names_absent
    intro present
    apply absent
    exact List.mem_append_left _ (by simpa only [List.map_map, Function.comp_def] using present)
  rw [inputAbsent, Option.none_or, ← List.map_flatMap]
  apply read_alias_lookup _ (read.name, read.ty)
  apply List.mem_flatMap.mpr
  refine ⟨read, member, ?_⟩
  obtain ⟨plain, supported, _⟩ := admitted read member
  rw [GenericStateCheckedReadDecode.supported_plain_read_bindings read plain supported]
  exact List.mem_singleton_self _

/-- Invert the actual native expected constructor and retain exact read alias
lookups in its accepted output frame. -/
theorem expected_read_alias_lookup (state : List StateDecl) [FlatRoot state] (ep : Entrypoint)
    (expected : Expected) (accepted : expectedEntrypoint state ep = .ok expected)
    (effects : ∀ effect ∈ ep.effects, ScalarGuardedPlanAdmission.ScalarEffect state effect) :
    ∃ (plan : Backend.Impact.Plan) (frame : OutputFrame),
      Backend.Impact.lower state ep = .ok plan ∧
      normalizeOutputs (entrypointSeedAliases ep plan) ep.circuit.outputs = .ok frame ∧
      ∀ read ∈ plan.reads.drop (Backend.Impact.publicInputReadCount ep.circuit.inputs),
        frame.1.lookup read.name = some (.input ("%input_" ++ read.name)) := by
  obtain ⟨plan, frame, _, _, _, _, _, _, _, _, _, lowered, normalized, _⟩ :=
    expectedEntrypoint_parts state ep expected accepted
  exact ⟨plan, frame, lowered, normalized,
    normalized_read_alias_lookup state ep plan frame lowered effects normalized⟩

end Noctium.Verification.GenericStateReadAliasLookup
