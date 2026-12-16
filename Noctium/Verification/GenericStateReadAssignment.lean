import Noctium.Verification.ScalarSourceReadTape
import Noctium.Verification.ScalarGuardedReadAdmission

namespace Noctium.Verification.GenericStateReadAssignment
open Backend NativeRelation GenericStateEffectValidation

def identifier (read : Impact.Read) : String := "%input_" ++ read.name

def keys (entries : List (Impact.Read × Scalar)) : List String :=
  entries.map (fun item => identifier item.1)

theorem keys_nodup_of_names (entries : List (Impact.Read × Scalar))
    (names : (entries.map (fun item => item.1.name)).Nodup) :
    (keys entries).Nodup := by
  have pairwiseNames := List.nodup_iff_pairwise_ne.mp names
  have pairwiseIdentifiers :
      List.Pairwise (fun left right : String => left ≠ right)
        ((entries.map (fun item => item.1.name)).map
          (fun name => "%input_" ++ name)) := List.Pairwise.map
    (fun name : String => "%input_" ++ name)
    (fun left right different => by
      intro same
      exact different ((String.append_right_inj "%input_").mp same))
    pairwiseNames
  apply List.nodup_iff_pairwise_ne.mpr
  simpa only [keys, identifier, List.map_map, Function.comp_def]
    using pairwiseIdentifiers

/-- Marker-aware scalar source recording and production lowering agree on the
projected names and types of every post-public read. -/
theorem source_read_metadata (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (ctx : EvalContext)
    (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × Scalar))
    (accepted : Impact.lower state entry = .ok plan)
    (effects : ∀ effect ∈ entry.effects,
      ScalarGuardedPlanAdmission.ScalarEffect state effect)
    (source : ScalarSourceReadTape.sourceReadInputsWithPagedMarkers ctx entry.effectGuards
      entry.pagedBindings entry.effects.zipIdx (Impact.publicInputReadCount entry.circuit.inputs)
      before = .ok (entries, after)) :
    (entries.map Prod.fst).map GenericStateCheckedReadTrace.readMetadata =
      (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)).map
        GenericStateCheckedReadTrace.readMetadata := by
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope
    state entry plan accepted effects
  have sourceShape := (ScalarSourceReadTape.sourceReadInputsWithPagedMarkers_sound ctx
    entry.effectGuards entry.pagedBindings entry.effects.zipIdx
    (Impact.publicInputReadCount entry.circuit.inputs) before after entries source).2.1
  rw [List.zipIdx_map_fst] at sourceShape
  obtain ⟨inputPlan, prefixAccepted, planShape⟩ :=
    ScalarEffectReadFacts.lower_postPublic_read_metadata state entry plan accepted scope
  have inputReadCount := GenericStateAdmissionPrefix.publicInputPlan_readCount_from
    entry.circuit.inputs {pagedBindings := entry.pagedBindings} inputPlan rfl prefixAccepted
  have inputBindings := Impact.publicInputPlan_pagedBindings entry.circuit.inputs
    {pagedBindings := entry.pagedBindings} inputPlan prefixAccepted
  rw [inputBindings, inputReadCount] at planShape
  exact sourceShape.trans planShape.symm

/-- The plain source recorder counts only source reads. Generated absence
names stay distinct and fresh independently of the plan's page markers. -/
private theorem source_names (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (ctx : EvalContext)
    (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × Scalar))
    (accepted : Impact.lower state entry = .ok plan)
    (effects : ∀ effect ∈ entry.effects,
      ScalarGuardedPlanAdmission.ScalarEffect state effect)
    (source : ScalarSourceReadTape.sourceReadInputs ctx entry.effectGuards
      entry.effects.zipIdx (Impact.publicInputReadCount entry.circuit.inputs)
      before = .ok (entries, after)) :
    (entries.map (fun item => item.1.name)).Nodup ∧
      ∀ name ∈ entries.map (fun item => item.1.name), name ∉ entry.circuit.inputs.map (·.name) := by
  have sourceShape := (ScalarSourceReadTape.sourceReadInputs_sound ctx
    entry.effectGuards entry.effects.zipIdx
    (Impact.publicInputReadCount entry.circuit.inputs) before after entries source).2.1
  rw [List.zipIdx_map_fst] at sourceShape
  have names := congrArg (List.map Prod.fst) sourceShape
  simp only [List.map_map, Function.comp_def, GenericStateCheckedReadTrace.readMetadata] at names
  rw [names]
  have scalar := ScalarGuardedActivityAdmission.scalar_state_effects_of_admitted
    state entry.effects effects
  have clear := GenericStateSourceNames.lower_source_names_unreserved state entry plan accepted
  obtain ⟨distinct, fresh⟩ := lower_scalar_read_destinations_fresh_unique
    state entry plan accepted scalar
  obtain ⟨unique, origins⟩ := ScalarReadNames.readChunkNames_fresh_unique entry.effects
    (Impact.publicInputReadCount entry.circuit.inputs) scalar distinct
    (fun name member => clear name (List.mem_append_right _ member))
  refine ⟨unique, ?_⟩
  intro name present input
  rcases origins name present with sourceName | ⟨position, _, generated⟩
  · apply fresh name sourceName
    simpa only [initialEffectTypeEnv, List.map_append, List.map_map, Function.comp_def]
      using List.mem_append_left (entry.circuit.outputs.map (·.name)) input
  · have unreserved := clear name (List.mem_append_left _ (List.mem_append_left _ input))
    rw [generated, ScalarReadNames.absenceName_reserved] at unreserved
    cases unreserved

/-- Every plain source read has a distinct assignment key. -/
theorem sourceReadInputs_distinct (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (ctx : EvalContext)
    (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × Scalar))
    (accepted : Impact.lower state entry = .ok plan)
    (effects : ∀ effect ∈ entry.effects,
      ScalarGuardedPlanAdmission.ScalarEffect state effect)
    (source : ScalarSourceReadTape.sourceReadInputs ctx entry.effectGuards
      entry.effects.zipIdx (Impact.publicInputReadCount entry.circuit.inputs)
      before = .ok (entries, after)) :
    (keys entries).Nodup := by
  exact keys_nodup_of_names entries
    (source_names state entry plan ctx before after entries accepted effects source).1

/-- Extend a canonical source-input assignment with the actual source read
values. Unmentioned identifiers retain their original assignment. -/
def assign (inputs : Assignment) (entries : List (Impact.Read × Scalar)) :
    Assignment :=
  fun name =>
    ((entries.map (fun item => (identifier item.1, item.2))).lookup name).getD
      (inputs name)

theorem assign_fresh (inputs : Assignment)
    (entries : List (Impact.Read × Scalar)) (name : String)
    (fresh : name ∉ keys entries) :
    assign inputs entries name = inputs name := by
  unfold assign
  have missing : (entries.map (fun item => (identifier item.1, item.2))).lookup
      name = none := by
    apply List.lookup_eq_none_iff.mpr
    intro pair member
    obtain ⟨entry, present, equal⟩ := List.mem_map.mp member
    subst pair
    have different : name ≠ identifier entry.1 := by
      intro same
      exact fresh (List.mem_map.mpr ⟨entry, present, same.symm⟩)
    simp [different]
  rw [missing]
  rfl

/-- A source read key never shadows a declared circuit input under scalar
read admission, including plans with page markers. -/
theorem assign_circuit_input (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (ctx : EvalContext)
    (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × Scalar)) (inputs : Assignment)
    (input : Input) (member : input ∈ entry.circuit.inputs)
    (accepted : Impact.lower state entry = .ok plan)
    (effects : ∀ effect ∈ entry.effects,
      ScalarGuardedPlanAdmission.ScalarEffect state effect)
    (source : ScalarSourceReadTape.sourceReadInputs ctx entry.effectGuards
      entry.effects.zipIdx (Impact.publicInputReadCount entry.circuit.inputs)
      before = .ok (entries, after)) :
    assign inputs entries ("%input_" ++ input.name) =
      inputs ("%input_" ++ input.name) := by
  apply assign_fresh
  intro collision
  obtain ⟨entryRead, entryMember, sameIdentifier⟩ :=
    List.mem_map.mp collision
  have fresh := (source_names state entry plan ctx before after entries accepted effects source).2
  have sameName : entryRead.1.name = input.name :=
    (String.append_right_inj "%input_").mp sameIdentifier
  exact fresh input.name (List.mem_map.mpr ⟨entryRead, entryMember, sameName⟩)
    (List.mem_map_of_mem member)

theorem assign_member (inputs : Assignment)
    (entries : List (Impact.Read × Scalar))
    (distinct : (keys entries).Nodup)
    (read : Impact.Read) (value : Scalar)
    (member : (read, value) ∈ entries) :
    assign inputs entries (identifier read) = value := by
  induction entries with
  | nil => cases member
  | cons head tail ih =>
    simp only [keys, List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp member with same | later
    · subst head
      simp [assign, identifier]
    · have different : identifier read ≠ identifier head.1 := by
        intro same
        exact distinct.1 (List.mem_map.mpr
          ⟨(read, value), later, by simpa [keys] using same⟩)
      have unequal : (identifier read == identifier head.1) = false := by
        simp [different]
      simp only [assign, List.map_cons, List.lookup_cons, unequal]
      exact ih distinct.2 later

end Noctium.Verification.GenericStateReadAssignment
