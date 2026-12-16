import Noctium.Verification.ScalarGuardedReadAdmission

namespace Noctium.Verification.GenericStateNativeReadNames

open Backend GenericStateCheckedReadTrace
open ScalarGuardedPlanAdmission (ScalarEffect)

/-- This is the generated absence alias in the production effect fold. -/
def absenceName (ordinal : Nat) : String := s!"_noctium_absence_{ordinal}"

private theorem publicInputReads_scalar (inputs : List Input)
    (compatible : ∀ input ∈ inputs, Impact.publicInputScalarCompatible input) :
    inputs.flatMap Impact.publicInputReads =
      (inputs.filter (·.visibility == .«public»)).map
        (fun input => ({name := input.name, ty := input.ty} : Impact.Read)) := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
    have head := compatible input (by simp)
    have tail := ih (fun other present => compatible other (by simp [present]))
    rw [List.flatMap_cons, tail, List.filter_cons]
    rcases head with privateInput | native | boolean | ⟨maximum, bounded⟩
    · simp [Impact.publicInputReads, privateInput]
    · cases visibility : input.visibility <;> simp [Impact.publicInputReads, visibility, native]
    · cases visibility : input.visibility <;> simp [Impact.publicInputReads, visibility, boolean]
    · cases visibility : input.visibility <;> simp [Impact.publicInputReads, visibility, bounded]

/-- The successful public-input fold emits precisely the declared public
scalar inputs in source order. -/
theorem publicInputPlan_reads (inputs : List Input) (initial result : Impact.Plan)
    (accepted : Impact.publicInputPlan inputs initial = .ok result)
    (compatible : ∀ input ∈ inputs, Impact.publicInputScalarCompatible input) :
    result.reads = initial.reads ++
      (inputs.filter (·.visibility == .«public»)).map
        (fun input => ({name := input.name, ty := input.ty} : Impact.Read)) := by
  rw [Impact.publicInputPlan_reads_order inputs initial result accepted,
    publicInputReads_scalar inputs compatible]

/-- The real public-input prefix and guarded scalar read tape have distinct
names. No ledger read shadows any circuit input or computed output. -/
theorem lower_native_read_names (state : List StateDecl) (ep : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state ep = .ok plan)
    (compatible : ∀ input ∈ ep.circuit.inputs, Impact.publicInputScalarCompatible input)
    (effects : ∀ effect ∈ ep.effects, ScalarEffect state effect) :
    (plan.reads.map (·.name)).Nodup ∧
      ∀ read ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs),
        read.name ∉ ep.circuit.inputs.map (·.name) ++ ep.circuit.outputs.map (·.name) := by
  let cutoff := Impact.publicInputReadCount ep.circuit.inputs
  let reads := plan.reads.drop cutoff
  let publicNames := (ep.circuit.inputs.filter (·.visibility == .«public»)).map (·.name)
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope
    state ep plan accepted effects
  obtain ⟨inputPlan, prefixAccepted, metadata⟩ :=
    ScalarSourceReadTape.lower_read_metadata_with_paged_markers
      state ep plan accepted scope
  have prefixReads := publicInputPlan_reads ep.circuit.inputs
    {pagedBindings := ep.pagedBindings} inputPlan prefixAccepted compatible
  have prefixNames : inputPlan.reads.map (·.name) = publicNames := by
    simp [prefixReads, publicNames, List.map_map, Function.comp_def]
  have count : inputPlan.reads.length = cutoff :=
    GenericStateAdmissionPrefix.publicInputPlan_readCount_from ep.circuit.inputs
      {pagedBindings := ep.pagedBindings} inputPlan rfl prefixAccepted
  obtain ⟨suffixInputPlan, suffixAccepted, suffix⟩ :=
    ScalarEffectReadFacts.lower_postPublic_read_metadata state ep plan accepted scope
  have sameInputPlan : suffixInputPlan = inputPlan :=
    Except.ok.inj (suffixAccepted.symm.trans prefixAccepted)
  subst suffixInputPlan
  rw [← suffix] at metadata
  have names : plan.reads.map (·.name) = publicNames ++ reads.map (·.name) := by
    have projected := congrArg (List.map Prod.fst) metadata
    simpa [planReadMetadata, readMetadata, List.map_map, Function.comp_def,
      prefixNames, reads, cutoff] using projected
  obtain ⟨_, fresh, distinct⟩ :=
    ScalarGuardedReadAdmission.lower_read_admission state ep plan accepted effects
  refine ⟨?_, fresh⟩
  rw [names]
  apply List.nodup_append.mpr
  refine ⟨GenericStateSourceNames.lower_public_input_names_unique state ep plan accepted,
    List.nodup_iff_pairwise_ne.mpr (distinct.map _ (fun _ _ different => different)), ?_⟩
  intro name inPublic other inReads same
  subst other
  obtain ⟨input, declared, rfl⟩ := List.mem_map.mp inPublic
  obtain ⟨read, member, same⟩ := List.mem_map.mp inReads
  apply fresh read member
  rw [same]
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mp declared).1)

end Noctium.Verification.GenericStateNativeReadNames
