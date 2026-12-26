import Noctium.Verification.ScalarEffectReadFacts
import Noctium.Verification.ScalarReadNames
import Noctium.Verification.GenericStateSourceNames

namespace Noctium.Verification.ScalarReadNameAdmission

open Backend
open GenericStateCheckedReadTrace
open GenericStateEffectValidation

private inductive PlannedReadNameOrigin (sources : List String)
    (ordinal : Nat) : String → Prop where
  | source {name : String} : name ∈ sources → PlannedReadNameOrigin sources ordinal name
  | absence {name : String} (position : Nat) : ordinal ≤ position →
      name = ScalarReadNames.absenceName position → PlannedReadNameOrigin sources ordinal name

private def plannedReadNames
    (effects : List Effect) (ordinal : Nat) : List String :=
  ((GenericStateCheckedReadTrace.readChunks effects ordinal).flatten).map Prod.fst

private theorem scalarReadDestinations_mem_cons (effect : Effect) {effects : List Effect}
    {name : String} (member : name ∈ scalarReadDestinations effects) :
    name ∈ scalarReadDestinations (effect :: effects) := by
  unfold scalarReadDestinations
  rw [List.filterMap_cons]
  split
  · simpa [scalarReadDestinations] using member
  · exact List.mem_cons_of_mem _ (by simpa [scalarReadDestinations] using member)

private theorem plannedReadNames_fresh_unique
    (effects : List Effect) (ordinal : Nat)
    (scope : ScalarStateEffects effects)
    (destinationsDistinct : (scalarReadDestinations effects).Nodup)
    (destinationsUnreserved : ∀ name ∈ scalarReadDestinations effects,
      name.startsWith "_noctium_" = false) :
    (plannedReadNames effects ordinal).Nodup ∧
      ∀ name ∈ plannedReadNames effects ordinal,
        PlannedReadNameOrigin (scalarReadDestinations effects) ordinal name := by
  induction scope generalizing ordinal with
  | nil =>
    simp [plannedReadNames, GenericStateCheckedReadTrace.readChunks]
  | @cons effect rest head tail ih =>
    have restDistinct : (scalarReadDestinations rest).Nodup := by
      cases head with
      | readCell name destination ty =>
        have all := destinationsDistinct
        simpa [scalarReadDestinations] using (List.nodup_cons.mp all).2
      | readMap name destination keyTy valueTy key =>
        have all := destinationsDistinct
        simpa [scalarReadDestinations] using (List.nodup_cons.mp all).2
      | require condition => simpa [scalarReadDestinations] using destinationsDistinct
      | writeCell name ty value => simpa [scalarReadDestinations] using destinationsDistinct
      | writeMap name keyTy valueTy key value =>
        simpa [scalarReadDestinations] using destinationsDistinct
      | requireAbsent name keyTy key => simpa [scalarReadDestinations] using destinationsDistinct
    have restUnreserved : ∀ name ∈ scalarReadDestinations rest,
        name.startsWith "_noctium_" = false := by
      intro name member
      exact destinationsUnreserved name (scalarReadDestinations_mem_cons effect member)
    cases head with
    | readCell name destination ty =>
      have notInRest : destination ∉ scalarReadDestinations rest :=
        (List.nodup_cons.mp (by simpa [scalarReadDestinations] using destinationsDistinct)).1
      have restProperties := ih (ordinal + 1) restDistinct restUnreserved
      have chunkNames : plannedReadNames (.readCell name destination ty :: rest) ordinal =
          destination :: plannedReadNames rest (ordinal + 1) := by
        simp [plannedReadNames, GenericStateCheckedReadTrace.readChunks,
          GenericStateCheckedReadTrace.readMetadata,
          GenericStateCheckedReadTrace.effectReadChunk]
      rw [chunkNames]
      constructor
      · apply List.nodup_cons.mpr
        refine ⟨?_, restProperties.1⟩
        intro member
        obtain origin := restProperties.2 destination member
        cases origin with
        | source sourceMember => exact notInRest sourceMember
        | absence position lower same =>
          have reserved := ScalarReadNames.absenceName_reserved position
          rw [← same] at reserved
          have clear := destinationsUnreserved destination (by simp [scalarReadDestinations])
          rw [clear] at reserved
          exact (Bool.false_ne_true reserved).elim
      · intro readName member
        simp only [List.mem_cons] at member
        rcases member with same | later
        · subst readName
          exact .source (by simp [scalarReadDestinations])
        · obtain origin := restProperties.2 readName later
          cases origin with
          | source sourceMember =>
            exact PlannedReadNameOrigin.source
              (scalarReadDestinations_mem_cons (.readCell name destination ty) sourceMember)
          | absence position lower same => exact .absence position (by omega) same
    | readMap name destination keyTy valueTy key =>
      have notInRest : destination ∉ scalarReadDestinations rest :=
        (List.nodup_cons.mp (by simpa [scalarReadDestinations] using destinationsDistinct)).1
      have restProperties := ih (ordinal + 1) restDistinct restUnreserved
      have chunkNames : plannedReadNames
          (.readMap name destination keyTy valueTy key :: rest) ordinal =
          destination :: plannedReadNames rest (ordinal + 1) := by
        simp [plannedReadNames, GenericStateCheckedReadTrace.readChunks,
          GenericStateCheckedReadTrace.readMetadata,
          GenericStateCheckedReadTrace.effectReadChunk]
      rw [chunkNames]
      constructor
      · apply List.nodup_cons.mpr
        refine ⟨?_, restProperties.1⟩
        intro member
        obtain origin := restProperties.2 destination member
        cases origin with
        | source sourceMember => exact notInRest sourceMember
        | absence position lower same =>
          have reserved := ScalarReadNames.absenceName_reserved position
          rw [← same] at reserved
          have clear := destinationsUnreserved destination (by simp [scalarReadDestinations])
          rw [clear] at reserved
          exact (Bool.false_ne_true reserved).elim
      · intro readName member
        simp only [List.mem_cons] at member
        rcases member with same | later
        · subst readName
          exact .source (by simp [scalarReadDestinations])
        · obtain origin := restProperties.2 readName later
          cases origin with
          | source sourceMember =>
            exact PlannedReadNameOrigin.source
              (scalarReadDestinations_mem_cons (.readMap name destination keyTy valueTy key) sourceMember)
          | absence position lower same => exact .absence position (by omega) same
    | requireAbsent name keyTy key =>
      have restProperties := ih (ordinal + 1) restDistinct restUnreserved
      have chunkNames : plannedReadNames
          (.requireAbsent name keyTy key :: rest) ordinal =
          ScalarReadNames.absenceName ordinal :: plannedReadNames rest (ordinal + 1) := by
        simp [plannedReadNames, GenericStateCheckedReadTrace.readChunks,
          GenericStateCheckedReadTrace.readMetadata,
          GenericStateCheckedReadTrace.effectReadChunk, ScalarReadNames.absenceName]
      rw [chunkNames]
      constructor
      · apply List.nodup_cons.mpr
        refine ⟨?_, restProperties.1⟩
        intro member
        obtain origin := restProperties.2 (ScalarReadNames.absenceName ordinal) member
        cases origin with
        | source sourceMember =>
          have reserved := ScalarReadNames.absenceName_reserved ordinal
          have clear := destinationsUnreserved _ sourceMember
          rw [clear] at reserved
          exact (Bool.false_ne_true reserved).elim
        | absence position lower same =>
          have positions := ScalarReadNames.absenceName_injective (by simpa using same)
          omega
      · intro readName member
        simp only [List.mem_cons] at member
        rcases member with same | later
        · subst readName
          exact .absence ordinal (by omega) rfl
        · obtain origin := restProperties.2 readName later
          cases origin with
          | source sourceMember =>
            exact PlannedReadNameOrigin.source
              (scalarReadDestinations_mem_cons (.requireAbsent name keyTy key) sourceMember)
          | absence position lower same => exact .absence position (by omega) same
    | writeMap name keyTy valueTy key value =>
      have restProperties := ih ordinal restDistinct restUnreserved
      have chunkNames : plannedReadNames
          (.writeMap name keyTy valueTy key value :: rest) ordinal =
          plannedReadNames rest ordinal := by
        simp [plannedReadNames, GenericStateCheckedReadTrace.readChunks,
          GenericStateCheckedReadTrace.readMetadata,
          GenericStateCheckedReadTrace.effectReadChunk]
      rw [chunkNames]
      constructor
      · simpa [scalarReadDestinations] using restProperties.1
      · intro readName member
        obtain origin := restProperties.2 readName member
        cases origin with
        | source sourceMember =>
          exact PlannedReadNameOrigin.source
            (scalarReadDestinations_mem_cons (.writeMap name keyTy valueTy key value) sourceMember)
        | absence position lower same => exact .absence position lower same
    | require condition =>
      have restProperties := ih ordinal restDistinct restUnreserved
      have chunkNames : plannedReadNames (.require condition :: rest) ordinal =
          plannedReadNames rest ordinal := by
        simp [plannedReadNames, GenericStateCheckedReadTrace.readChunks,
          GenericStateCheckedReadTrace.readMetadata,
          GenericStateCheckedReadTrace.effectReadChunk]
      rw [chunkNames]
      constructor
      · simpa [scalarReadDestinations] using restProperties.1
      · intro readName member
        obtain origin := restProperties.2 readName member
        cases origin with
        | source sourceMember =>
          exact PlannedReadNameOrigin.source
            (scalarReadDestinations_mem_cons (.require condition) sourceMember)
        | absence position lower same => exact .absence position lower same
    | writeCell name ty value =>
      have restProperties := ih ordinal restDistinct restUnreserved
      have chunkNames : plannedReadNames (.writeCell name ty value :: rest) ordinal =
          plannedReadNames rest ordinal := by
        simp [plannedReadNames, GenericStateCheckedReadTrace.readChunks,
          GenericStateCheckedReadTrace.readMetadata,
          GenericStateCheckedReadTrace.effectReadChunk]
      rw [chunkNames]
      constructor
      · simpa [scalarReadDestinations] using restProperties.1
      · intro readName member
        obtain origin := restProperties.2 readName member
        cases origin with
        | source sourceMember =>
          exact PlannedReadNameOrigin.source
            (scalarReadDestinations_mem_cons (.writeCell name ty value) sourceMember)
        | absence position lower same => exact .absence position lower same

private theorem lower_circuit_names_unreserved (state : List StateDecl)
    (ep : Entrypoint) (plan : Impact.Plan)
    (lowered : Impact.lower state ep = .ok plan) :
    ∀ name ∈ ep.circuit.inputs.map (·.name) ++ ep.circuit.outputs.map (·.name),
      name.startsWith "_noctium_" = false := by
  have clear := GenericStateSourceNames.lower_production_source_names_unreserved
    state ep plan lowered
  intro name member
  have sourceMember : name ∈ Impact.sourceNames ep := by
    unfold Impact.sourceNames
    simp only [List.append_assoc, List.mem_append] at member ⊢
    rcases member with input | output
    · exact Or.inl input
    · exact Or.inr (Or.inl output)
  exact clear name sourceMember

private theorem lower_scalar_destinations_unreserved (state : List StateDecl)
    (ep : Entrypoint) (plan : Impact.Plan)
    (lowered : Impact.lower state ep = .ok plan) :
    ∀ name ∈ scalarReadDestinations ep.effects,
      name.startsWith "_noctium_" = false := by
  have clear := GenericStateSourceNames.lower_production_source_names_unreserved
    state ep plan lowered
  intro name member
  have sourceMember : name ∈ Impact.sourceNames ep := by
    unfold Impact.sourceNames
    simp only [List.append_assoc, List.mem_append]
    apply Or.inr (Or.inr _)
    obtain ⟨effect, present, named⟩ := List.mem_filterMap.mp member
    apply List.mem_flatMap.mpr
    refine ⟨effect, present, ?_⟩
    cases effect <;> simp at named
    all_goals simp [named]
  exact clear name sourceMember

/-- Names in the accepted guarded scalar read suffix stay fresh from circuit
bindings and pairwise distinct, including generated absence aliases. -/
theorem lower_scalar_read_names (state : List StateDecl)
    (ep : Entrypoint) (plan : Impact.Plan)
    (lowered : Impact.lower state ep = .ok plan)
    (scalar : ScalarStateEffects ep.effects)
    (scope : GuardedScalarReadEffects ep.effectGuards (ep.effects.zipIdx)) :
    let reads := plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)
    (∀ readSpec ∈ reads,
      readSpec.name ∉ ep.circuit.inputs.map (·.name) ++ ep.circuit.outputs.map (·.name)) ∧
      reads.Pairwise (fun left right => left.name ≠ right.name) := by
  let ordinal := Impact.publicInputReadCount ep.circuit.inputs
  let reads := plan.reads.drop ordinal
  have circuitNamesClear := lower_circuit_names_unreserved state ep plan lowered
  obtain ⟨distinctDestinations, freshDestinations⟩ :=
    GenericStateEffectValidation.lower_scalar_read_destinations_fresh_unique
      state ep plan lowered scalar
  have destinationsClear :=
    lower_scalar_destinations_unreserved state ep plan lowered
  obtain ⟨inputPlan, inputAccepted, metadata⟩ :=
    ScalarEffectReadFacts.lower_postPublic_read_metadata state ep plan lowered scope
  obtain ⟨distinctNames, origins⟩ := plannedReadNames_fresh_unique
    ep.effects inputPlan.reads.length scalar
    distinctDestinations destinationsClear
  have names : reads.map (·.name) =
      plannedReadNames ep.effects inputPlan.reads.length := by
    have projected := congrArg (List.map Prod.fst) metadata
    simpa [plannedReadNames, reads, ordinal,
      GenericStateCheckedReadTrace.readMetadata, List.map_map, Function.comp_def] using projected
  constructor
  · intro read member inCircuit
    have nameMember : read.name ∈
        plannedReadNames ep.effects inputPlan.reads.length := by
      rw [← names]
      exact List.mem_map_of_mem member
    have origin := origins read.name nameMember
    cases origin with
    | source sourceMember =>
      have fresh := freshDestinations read.name sourceMember
      have freshCircuit : read.name ∉
          ep.circuit.inputs.map (·.name) ++ ep.circuit.outputs.map (·.name) := by
        simpa [GenericStateEffectValidation.initialEffectTypeEnv,
          List.map_append, List.map_map, Function.comp_def] using fresh
      exact freshCircuit inCircuit
    | absence position lower same =>
      have circuitClear := circuitNamesClear read.name inCircuit
      have reserved : read.name.startsWith "_noctium_" = true := by
        rw [same]
        exact ScalarReadNames.absenceName_reserved position
      rw [reserved] at circuitClear
      cases circuitClear
  · apply List.Pairwise.of_map (fun read : Impact.Read => read.name)
    · intro left right different
      exact different
    · rw [names]
      exact List.nodup_iff_pairwise_ne.mp distinctNames

end Noctium.Verification.ScalarReadNameAdmission
