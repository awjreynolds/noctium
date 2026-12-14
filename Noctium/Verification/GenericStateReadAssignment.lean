import Noctium.Verification.ScalarSourceReadTape
import Noctium.Verification.ScalarGuardedReadAdmission

namespace Noctium.Verification.GenericStateReadAssignment
open Backend NativeRelation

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

/-- Scalar guarded source recording and production lowering agree on the
projected names and types of every post-public read. -/
theorem source_read_metadata (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (ctx : EvalContext)
    (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × Scalar))
    (accepted : Impact.lower state entry = .ok plan)
    (effects : ∀ effect ∈ entry.effects,
      ScalarGuardedPlanAdmission.ScalarEffect state effect)
    (source : ScalarSourceReadTape.sourceReadInputs ctx entry.effectGuards
      entry.effects.zipIdx (Impact.publicInputReadCount entry.circuit.inputs)
      before = .ok (entries, after)) :
    (entries.map Prod.fst).map GenericStateCheckedReadTrace.readMetadata =
      (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)).map
        GenericStateCheckedReadTrace.readMetadata := by
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope
    state entry plan accepted effects
  have sourceShape := (ScalarSourceReadTape.sourceReadInputs_sound ctx
    entry.effectGuards entry.effects.zipIdx
    (Impact.publicInputReadCount entry.circuit.inputs) before after entries source).2.1
  have zipped : (entry.effects.zipIdx).map Prod.fst = entry.effects := by
    simpa using (List.zipIdx_map_fst 0 entry.effects)
  rw [zipped] at sourceShape
  have planShape := ScalarEffectReadFacts.lower_postPublic_read_metadata
    state entry plan accepted scope
  exact sourceShape.trans planShape.symm

/-- Canonical scalar source read keys are distinct because their projected
names match the admitted, pairwise-distinct production read suffix. -/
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
  have metadata := source_read_metadata state entry plan ctx before after entries
    accepted effects source
  have readScope := ScalarGuardedReadAdmission.lower_read_admission
    state entry plan accepted effects
  have readNames : ((plan.reads.drop
      (Impact.publicInputReadCount entry.circuit.inputs)).map (·.name)).Nodup := by
    exact List.nodup_iff_pairwise_ne.mpr
      (List.Pairwise.map (fun read : Impact.Read => read.name)
        (fun _ _ different => different) readScope.2.2)
  have entryNames : (entries.map (fun item => item.1.name)).Nodup := by
    have names := congrArg (List.map Prod.fst) metadata
    simp only [List.map_map, Function.comp_def,
      GenericStateCheckedReadTrace.readMetadata] at names
    rw [names]
    exact readNames
  exact keys_nodup_of_names entries entryNames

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
read admission. The comparison uses metadata, not full read descriptors. -/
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
  have metadata := source_read_metadata state entry plan ctx before after entries
    accepted effects source
  have metadataMember : GenericStateCheckedReadTrace.readMetadata entryRead.1 ∈
      (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)).map
        GenericStateCheckedReadTrace.readMetadata := by
    rw [← metadata]
    exact List.mem_map.mpr ⟨entryRead.1,
      List.mem_map.mpr ⟨entryRead, entryMember, rfl⟩, rfl⟩
  obtain ⟨read, readMember, sameMetadata⟩ := List.mem_map.mp metadataMember
  have sameName : read.name = input.name := by
    have readName : read.name = entryRead.1.name := congrArg Prod.fst sameMetadata
    exact readName.trans ((String.append_right_inj "%input_").mp sameIdentifier)
  have admitted := ScalarGuardedReadAdmission.lower_read_admission
    state entry plan accepted effects
  exact admitted.2.1 read readMember (List.mem_append_left _
    (List.mem_map.mpr ⟨input, member, sameName.symm⟩))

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
