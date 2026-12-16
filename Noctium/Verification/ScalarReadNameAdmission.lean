import Noctium.Verification.ScalarEffectReadFacts
import Noctium.Verification.ScalarReadNames
import Noctium.Verification.GenericStateSourceNames

namespace Noctium.Verification.ScalarReadNameAdmission

open Backend
open GenericStateCheckedReadTrace
open GenericStateEffectValidation

private inductive MarkerAwareReadNameOrigin (sources : List String)
    (ordinal : Nat) : String → Prop where
  | source {name : String} : name ∈ sources → MarkerAwareReadNameOrigin sources ordinal name
  | absence {name : String} (position : Nat) : ordinal ≤ position →
      name = ScalarReadNames.absenceName position → MarkerAwareReadNameOrigin sources ordinal name
  | marker {name : String} (position : Nat) : ordinal ≤ position →
      name = ScalarSourceReadTape.boundPagedMarkerName position →
      MarkerAwareReadNameOrigin sources ordinal name

private def markerAwareReadNames (bindings : List PagedOpaqueBinding)
    (effects : List Effect) (ordinal : Nat) : List String :=
  ((ScalarSourceReadTape.readChunksWithPagedMarkers bindings effects ordinal).flatten).map Prod.fst

private theorem scalarReadDestinations_mem_cons (effect : Effect) {effects : List Effect}
    {name : String} (member : name ∈ scalarReadDestinations effects) :
    name ∈ scalarReadDestinations (effect :: effects) := by
  unfold scalarReadDestinations
  rw [List.filterMap_cons]
  split
  · simpa [scalarReadDestinations] using member
  · exact List.mem_cons_of_mem _ (by simpa [scalarReadDestinations] using member)

private theorem markerName_injective {left right : Nat}
    (same : ScalarSourceReadTape.boundPagedMarkerName left =
      ScalarSourceReadTape.boundPagedMarkerName right) : left = right := by
  apply Nat.repr_injective
  exact (String.append_right_inj "_noctium_paged_marker_").mp (by
    simpa [ScalarSourceReadTape.boundPagedMarkerName] using same)

private theorem markerName_reserved (position : Nat) :
    (ScalarSourceReadTape.boundPagedMarkerName position).startsWith "_noctium_" = true := by
  rw [String.startsWith_string_iff]
  change "_noctium_".toList <+:
    ("_noctium_paged_marker_" ++ position.repr).toList
  rw [String.toList_append]
  exact ⟨"paged_marker_".toList ++ position.repr.toList, by simp⟩

private theorem absence_marker_ne (absencePosition markerPosition : Nat) :
    ScalarReadNames.absenceName absencePosition ≠
      ScalarSourceReadTape.boundPagedMarkerName markerPosition := by
  intro same
  have absencePrefix :
      (ScalarReadNames.absenceName absencePosition).startsWith "_noctium_absence_" = true := by
    rw [String.startsWith_string_iff]
    change "_noctium_absence_".toList <+:
      ("_noctium_absence_" ++ toString absencePosition).toList
    rw [String.toList_append]
    exact ⟨(toString absencePosition).toList, by simp⟩
  have markerNotPrefix :
      (ScalarSourceReadTape.boundPagedMarkerName markerPosition).startsWith
        "_noctium_absence_" = false := by
    rw [String.startsWith_string_eq_false_iff]
    change ¬ "_noctium_absence_".toList <+:
      ("_noctium_paged_marker_" ++ markerPosition.repr).toList
    rintro ⟨suffix, equality⟩
    have differentTails : "_absence_".toList ++ suffix =
        "paged_marker_".toList ++ markerPosition.repr.toList := by
      apply (List.append_right_inj "_noctium_".toList).mp
      simpa [String.toList_append, List.append_assoc] using equality
    have firstCharacters := congrArg List.head? differentTails
    simp at firstCharacters
  rw [same] at absencePrefix
  rw [markerNotPrefix] at absencePrefix
  cases absencePrefix

private theorem markerAwareReadNames_fresh_unique
    (bindings : List PagedOpaqueBinding) (effects : List Effect) (ordinal : Nat)
    (scope : ScalarStateEffects effects)
    (destinationsDistinct : (scalarReadDestinations effects).Nodup)
    (destinationsUnreserved : ∀ name ∈ scalarReadDestinations effects,
      name.startsWith "_noctium_" = false) :
    (markerAwareReadNames bindings effects ordinal).Nodup ∧
      ∀ name ∈ markerAwareReadNames bindings effects ordinal,
        MarkerAwareReadNameOrigin (scalarReadDestinations effects) ordinal name := by
  induction scope generalizing ordinal with
  | nil =>
    simp [markerAwareReadNames, ScalarSourceReadTape.readChunksWithPagedMarkers,
      GenericStateGuardTape.readChunksWithPagedMarkers]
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
      have chunkNames : markerAwareReadNames bindings (.readCell name destination ty :: rest) ordinal =
          destination :: markerAwareReadNames bindings rest (ordinal + 1) := by
        simp [markerAwareReadNames, ScalarSourceReadTape.readChunksWithPagedMarkers,
          GenericStateGuardTape.readChunksWithPagedMarkers,
          GenericStateGuardTape.effectReadChunkWithPagedMarkers,
          GenericStateGuardTape.boundPagedMarkerReadChunk,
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
        | marker position lower same =>
          have reserved := markerName_reserved position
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
            exact MarkerAwareReadNameOrigin.source
              (scalarReadDestinations_mem_cons (.readCell name destination ty) sourceMember)
          | absence position lower same => exact .absence position (by omega) same
          | marker position lower same => exact .marker position (by omega) same
    | readMap name destination keyTy valueTy key =>
      have notInRest : destination ∉ scalarReadDestinations rest :=
        (List.nodup_cons.mp (by simpa [scalarReadDestinations] using destinationsDistinct)).1
      have restProperties := ih (ordinal + 1) restDistinct restUnreserved
      have chunkNames : markerAwareReadNames bindings
          (.readMap name destination keyTy valueTy key :: rest) ordinal =
          destination :: markerAwareReadNames bindings rest (ordinal + 1) := by
        simp [markerAwareReadNames, ScalarSourceReadTape.readChunksWithPagedMarkers,
          GenericStateGuardTape.readChunksWithPagedMarkers,
          GenericStateGuardTape.effectReadChunkWithPagedMarkers,
          GenericStateGuardTape.boundPagedMarkerReadChunk,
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
        | marker position lower same =>
          have reserved := markerName_reserved position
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
            exact MarkerAwareReadNameOrigin.source
              (scalarReadDestinations_mem_cons (.readMap name destination keyTy valueTy key) sourceMember)
          | absence position lower same => exact .absence position (by omega) same
          | marker position lower same => exact .marker position (by omega) same
    | requireAbsent name keyTy key =>
      have restProperties := ih (ordinal + 1) restDistinct restUnreserved
      have chunkNames : markerAwareReadNames bindings
          (.requireAbsent name keyTy key :: rest) ordinal =
          ScalarReadNames.absenceName ordinal :: markerAwareReadNames bindings rest (ordinal + 1) := by
        simp [markerAwareReadNames, ScalarSourceReadTape.readChunksWithPagedMarkers,
          GenericStateGuardTape.readChunksWithPagedMarkers,
          GenericStateGuardTape.effectReadChunkWithPagedMarkers,
          GenericStateGuardTape.boundPagedMarkerReadChunk,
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
        | marker position lower same =>
          exact (absence_marker_ne ordinal position same).elim
      · intro readName member
        simp only [List.mem_cons] at member
        rcases member with same | later
        · subst readName
          exact .absence ordinal (by omega) rfl
        · obtain origin := restProperties.2 readName later
          cases origin with
          | source sourceMember =>
            exact MarkerAwareReadNameOrigin.source
              (scalarReadDestinations_mem_cons (.requireAbsent name keyTy key) sourceMember)
          | absence position lower same => exact .absence position (by omega) same
          | marker position lower same => exact .marker position (by omega) same
    | writeMap name keyTy valueTy key value =>
      cases found : bindings.find? (fun binding => binding.pages == name) with
      | none =>
        have restProperties := ih ordinal restDistinct restUnreserved
        have chunkNames : markerAwareReadNames bindings
            (.writeMap name keyTy valueTy key value :: rest) ordinal =
            markerAwareReadNames bindings rest ordinal := by
          simp [markerAwareReadNames, ScalarSourceReadTape.readChunksWithPagedMarkers,
            GenericStateGuardTape.readChunksWithPagedMarkers,
            GenericStateGuardTape.effectReadChunkWithPagedMarkers,
            GenericStateGuardTape.boundPagedMarkerReadChunk,
            GenericStateCheckedReadTrace.readMetadata,
            GenericStateCheckedReadTrace.effectReadChunk, found]
        rw [chunkNames]
        constructor
        · simpa [scalarReadDestinations] using restProperties.1
        · intro readName member
          obtain origin := restProperties.2 readName member
          cases origin with
          | source sourceMember =>
            exact MarkerAwareReadNameOrigin.source
              (scalarReadDestinations_mem_cons (.writeMap name keyTy valueTy key value) sourceMember)
          | absence position lower same => exact .absence position lower same
          | marker position lower same => exact .marker position lower same
      | some binding =>
        have restProperties := ih (ordinal + 1) restDistinct restUnreserved
        have chunkNames : markerAwareReadNames bindings
            (.writeMap name keyTy valueTy key value :: rest) ordinal =
            ScalarSourceReadTape.boundPagedMarkerName ordinal ::
              markerAwareReadNames bindings rest (ordinal + 1) := by
          simp [markerAwareReadNames, ScalarSourceReadTape.readChunksWithPagedMarkers,
            GenericStateGuardTape.readChunksWithPagedMarkers,
            GenericStateGuardTape.effectReadChunkWithPagedMarkers,
            GenericStateGuardTape.boundPagedMarkerReadChunk,
            GenericStateCheckedReadTrace.readMetadata,
            GenericStateCheckedReadTrace.effectReadChunk, found,
            ScalarSourceReadTape.boundPagedMarkerName, GenericStateGuardTape.pagedMarkerName]
        rw [chunkNames]
        constructor
        · apply List.nodup_cons.mpr
          refine ⟨?_, restProperties.1⟩
          intro member
          obtain origin := restProperties.2
            (ScalarSourceReadTape.boundPagedMarkerName ordinal) member
          cases origin with
          | source sourceMember =>
            have reserved := markerName_reserved ordinal
            have clear := destinationsUnreserved _ sourceMember
            rw [clear] at reserved
            exact (Bool.false_ne_true reserved).elim
          | absence position lower same =>
            exact (absence_marker_ne position ordinal same.symm).elim
          | marker position lower same =>
            have positions := markerName_injective same
            omega
        · intro readName member
          simp only [List.mem_cons] at member
          rcases member with same | later
          · subst readName
            exact .marker ordinal (by omega) rfl
          · obtain origin := restProperties.2 readName later
            cases origin with
            | source sourceMember =>
              exact MarkerAwareReadNameOrigin.source
                (scalarReadDestinations_mem_cons (.writeMap name keyTy valueTy key value) sourceMember)
            | absence position lower same => exact .absence position (by omega) same
            | marker position lower same => exact .marker position (by omega) same
    | require condition =>
      have restProperties := ih ordinal restDistinct restUnreserved
      have chunkNames : markerAwareReadNames bindings (.require condition :: rest) ordinal =
          markerAwareReadNames bindings rest ordinal := by
        simp [markerAwareReadNames, ScalarSourceReadTape.readChunksWithPagedMarkers,
          GenericStateGuardTape.readChunksWithPagedMarkers,
          GenericStateGuardTape.effectReadChunkWithPagedMarkers,
          GenericStateGuardTape.boundPagedMarkerReadChunk,
          GenericStateCheckedReadTrace.readMetadata,
          GenericStateCheckedReadTrace.effectReadChunk]
      rw [chunkNames]
      constructor
      · simpa [scalarReadDestinations] using restProperties.1
      · intro readName member
        obtain origin := restProperties.2 readName member
        cases origin with
        | source sourceMember =>
          exact MarkerAwareReadNameOrigin.source
            (scalarReadDestinations_mem_cons (.require condition) sourceMember)
        | absence position lower same => exact .absence position lower same
        | marker position lower same => exact .marker position lower same
    | writeCell name ty value =>
      have restProperties := ih ordinal restDistinct restUnreserved
      have chunkNames : markerAwareReadNames bindings (.writeCell name ty value :: rest) ordinal =
          markerAwareReadNames bindings rest ordinal := by
        simp [markerAwareReadNames, ScalarSourceReadTape.readChunksWithPagedMarkers,
          GenericStateGuardTape.readChunksWithPagedMarkers,
          GenericStateGuardTape.effectReadChunkWithPagedMarkers,
          GenericStateGuardTape.boundPagedMarkerReadChunk,
          GenericStateCheckedReadTrace.readMetadata,
          GenericStateCheckedReadTrace.effectReadChunk]
      rw [chunkNames]
      constructor
      · simpa [scalarReadDestinations] using restProperties.1
      · intro readName member
        obtain origin := restProperties.2 readName member
        cases origin with
        | source sourceMember =>
          exact MarkerAwareReadNameOrigin.source
            (scalarReadDestinations_mem_cons (.writeCell name ty value) sourceMember)
        | absence position lower same => exact .absence position lower same
        | marker position lower same => exact .marker position lower same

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
  obtain ⟨distinctNames, origins⟩ := markerAwareReadNames_fresh_unique
    inputPlan.pagedBindings ep.effects inputPlan.reads.length scalar
    distinctDestinations destinationsClear
  have names : reads.map (·.name) =
      markerAwareReadNames inputPlan.pagedBindings ep.effects inputPlan.reads.length := by
    have projected := congrArg (List.map Prod.fst) metadata
    simpa [markerAwareReadNames, reads, ordinal,
      GenericStateCheckedReadTrace.readMetadata, List.map_map, Function.comp_def] using projected
  constructor
  · intro read member inCircuit
    have nameMember : read.name ∈
        markerAwareReadNames inputPlan.pagedBindings ep.effects inputPlan.reads.length := by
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
    | marker position lower same =>
      have circuitClear := circuitNamesClear read.name inCircuit
      have reserved : read.name.startsWith "_noctium_" = true := by
        rw [same]
        exact markerName_reserved position
      rw [reserved] at circuitClear
      cases circuitClear
  · apply List.Pairwise.of_map (fun read : Impact.Read => read.name)
    · intro left right different
      exact different
    · rw [names]
      exact List.nodup_iff_pairwise_ne.mp distinctNames

end Noctium.Verification.ScalarReadNameAdmission
