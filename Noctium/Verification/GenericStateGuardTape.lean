import Noctium.Verification.GenericStateReadTape

namespace Noctium.Verification.GenericStateGuardTape
open Backend

private theorem bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private def absenceName (ordinal : Nat) : String := s!"_noctium_absence_{ordinal}"

/-- The actual source effect's guard contribution at the live read count. -/
def effectGuardChunk (effect : Effect) (ordinal : Nat) : List (Expr .bool) :=
  match effect with
  | .require condition => [condition]
  | .requireAbsent .. =>
    [.eq (.ref (absenceName ordinal) : Expr .bool)
      (.bool false)]
  | _ => []

def guardChunks : List Effect → Nat → List (List (Expr .bool))
  | [], _ => []
  | effect :: rest, ordinal =>
    effectGuardChunk effect ordinal ::
      guardChunks rest (ordinal + (GenericStateReadTape.effectReadChunk effect ordinal).length)

def pagedMarkerName (ordinal : Nat) : String :=
  toString "_noctium_paged_marker_" ++ ordinal.repr

def boundPagedMarkerReadChunk (bindings : List PagedOpaqueBinding)
    (effect : Effect) (ordinal : Nat) : List Impact.Read :=
  match effect with
  | .writeMap name .. =>
    if (bindings.find? (fun binding => binding.pages == name)).isSome then
      [{name := pagedMarkerName ordinal, ty := .bool}]
    else []
  | _ => []

/-- Read descriptors used to advance the live ordinal for marker-aware guard
chunks. The ordinary metadata is projected to name and type; a bound page
write adds the production marker descriptor. -/
def effectReadChunkWithPagedMarkers (bindings : List PagedOpaqueBinding)
    (effect : Effect) (ordinal : Nat) : List Impact.Read :=
  let source := (GenericStateCheckedReadTrace.effectReadChunk effect ordinal).map
    (fun metadata => {name := metadata.1, ty := metadata.2})
  source ++ boundPagedMarkerReadChunk bindings effect (ordinal + source.length)

/-- One metadata chunk per source effect, including production marker reads.
Later source ordinals use the expanded chunk size. -/
def readChunksWithPagedMarkers (bindings : List PagedOpaqueBinding) :
    List Effect → Nat → List (List GenericStateCheckedReadTrace.ReadMetadata)
  | [], _ => []
  | effect :: rest, ordinal =>
    let chunk := effectReadChunkWithPagedMarkers bindings effect ordinal
    chunk.map GenericStateCheckedReadTrace.readMetadata ::
      readChunksWithPagedMarkers bindings rest (ordinal + chunk.length)

private def boundPagedMarkerGuardChunk (bindings : List PagedOpaqueBinding)
    (effect : Effect) (ordinal : Nat) : List (Expr .bool) :=
  match effect with
  | .writeMap name .. =>
    if (bindings.find? (fun binding => binding.pages == name)).isSome then
      [.eq (.ref (pagedMarkerName ordinal) : Expr .bool) (.bool false)]
    else []
  | _ => []

/-- Source guards followed by the marker-false guard emitted before a bound
page write. No-binding effects retain their original guard chunk. -/
def effectGuardChunkWithPagedMarkers (bindings : List PagedOpaqueBinding)
    (effect : Effect) (ordinal : Nat) : List (Expr .bool) :=
  effectGuardChunk effect ordinal ++ boundPagedMarkerGuardChunk bindings effect ordinal

/-- Effects that do not write a bound paged Map retain the source guard chunk.
Bound page writes still contribute their marker-false guard. -/
theorem effectGuardChunkWithPagedMarkers_noPagedMapWrite (bindings : List PagedOpaqueBinding)
    (effect : Effect) (ordinal : Nat)
    (noPagedMapWrite : GuardedEffectPrefix.ReadTraceNoPagedMapWrite bindings effect) :
    effectGuardChunkWithPagedMarkers bindings effect ordinal = effectGuardChunk effect ordinal := by
  cases effect with
  | writeMap name keyTy valueTy key value =>
    have noBinding : bindings.find? (fun binding => binding.pages == name) = none := by
      simpa [GuardedEffectPrefix.ReadTraceNoPagedMapWrite] using noPagedMapWrite
    simp [effectGuardChunkWithPagedMarkers, boundPagedMarkerGuardChunk, noBinding]
  | _ =>
    simp [effectGuardChunkWithPagedMarkers, boundPagedMarkerGuardChunk]

private theorem appendEffectWithActivity_boundPagedMapWrite_plan_shape
    (state : List StateDecl) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (guard : Option (Expr .bool))
    (before after : Impact.Plan)
    (bound : before.pagedBindings.find? (fun binding => binding.pages == name) ≠ none)
    (accepted : Impact.appendEffectWithActivity state
      (.writeMap name keyTy valueTy key value) guard before = .ok after) :
    after.reads = before.reads ++
        [{name := pagedMarkerName before.reads.length, ty := .bool}] ∧
      after.pagedBindings = before.pagedBindings := by
  cases guard <;> (
    unfold Impact.appendEffectWithActivity at accepted
    simp only [bind_ok] at accepted
    rcases accepted with ⟨lowered, loweredAccepted, raw, rawAccepted, wrapperAccepted⟩
    have loweredShape : ∃ guardedKey : Expr keyTy, ∃ guardedValue : Expr valueTy,
        lowered = .writeMap name keyTy valueTy guardedKey guardedValue := by
      simp only [Pure.pure, Except.pure] at loweredAccepted
      cases loweredAccepted
      exact ⟨_, _, rfl⟩
    rcases loweredShape with ⟨guardedKey, guardedValue, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, readShape, _, bindingShape, _⟩ :=
      Impact.appendEffect_pagedMapWrite_operation_shape state name keyTy valueTy
        guardedKey guardedValue before raw bound rawAccepted
    have wrapperReads : after.reads = raw.reads := by
      have projected := congrArg (Except.map Impact.Plan.reads) wrapperAccepted
      cases activity : before.activityGuards <;>
        simp [activity, Pure.pure, Except.pure, Except.map] at projected
      all_goals exact projected.symm
    have wrapperBindings : after.pagedBindings = raw.pagedBindings := by
      have projected := congrArg (Except.map Impact.Plan.pagedBindings) wrapperAccepted
      cases activity : before.activityGuards <;>
        simp [activity, Pure.pure, Except.pure, Except.map] at projected
      all_goals exact projected.symm
    constructor
    · rw [wrapperReads, readShape]
      rfl
    · exact wrapperBindings.trans bindingShape)

/-- Without paged bindings, the marker-aware guard chunk retains the original
source guard expression and order. -/
theorem effectGuardChunkWithPagedMarkers_noBindings (effect : Effect) (ordinal : Nat) :
    effectGuardChunkWithPagedMarkers [] effect ordinal = effectGuardChunk effect ordinal := by
  cases effect <;>
    simp [effectGuardChunkWithPagedMarkers, boundPagedMarkerGuardChunk, List.find?]

/-- Marker-aware guard chunks advance by every source read and every
production-generated page marker read. -/
def guardChunksWithPagedMarkers (bindings : List PagedOpaqueBinding) :
    List Effect → Nat → List (List (Expr .bool))
  | [], _ => []
  | effect :: rest, ordinal =>
    effectGuardChunkWithPagedMarkers bindings effect ordinal ::
      guardChunksWithPagedMarkers bindings rest
        (ordinal + (effectReadChunkWithPagedMarkers bindings effect ordinal).length)

/-- The accepted production page write exposes both its marker read and its
marker-false guard in the exact source-order chunks. -/
theorem appendEffect_boundPagedMapWrite_tape_chunks
    (state : List StateDecl) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy)
    (before after : Impact.Plan)
    (bound : before.pagedBindings.find? (fun binding => binding.pages == name) ≠ none)
    (accepted : Impact.appendEffect state
      (.writeMap name keyTy valueTy key value) before = .ok after) :
    after.reads = before.reads ++
        effectReadChunkWithPagedMarkers before.pagedBindings
          (.writeMap name keyTy valueTy key value) before.reads.length ∧
      after.guards = before.guards ++
        effectGuardChunkWithPagedMarkers before.pagedBindings
          (.writeMap name keyTy valueTy key value) before.reads.length := by
  have bindingFound : ∃ binding,
      before.pagedBindings.find? (fun binding => binding.pages == name) = some binding := by
    cases result : before.pagedBindings.find? (fun binding => binding.pages == name) with
    | none => exact False.elim (bound result)
    | some binding =>
      refine ⟨binding, ?_⟩
      simpa using result
  rcases bindingFound with ⟨binding, found⟩
  obtain ⟨_, _, _, _, _, _, _, markerReads, markerGuards, _⟩ :=
    Impact.appendEffect_pagedMapWrite_operation_shape state name keyTy valueTy key value
      before after bound accepted
  constructor
  · rw [markerReads]
    simp [effectReadChunkWithPagedMarkers, GenericStateCheckedReadTrace.effectReadChunk,
      boundPagedMarkerReadChunk, found, pagedMarkerName]
  · rw [markerGuards]
    simp [effectGuardChunkWithPagedMarkers, effectGuardChunk,
      boundPagedMarkerGuardChunk, found, pagedMarkerName]

/-- The marker-aware descriptor chunk matches the exact read metadata
reported by the reviewed production marker lemma. -/
theorem appendEffectWithActivity_boundPagedMapWrite_read_metadata
    (state : List StateDecl) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy)
    (guard : Option (Expr .bool)) (before after : Impact.Plan)
    (bound : before.pagedBindings.find? (fun binding => binding.pages == name) ≠ none)
    (accepted : Impact.appendEffectWithActivity state
      (.writeMap name keyTy valueTy key value) guard before = .ok after) :
    GenericStateCheckedReadTrace.planReadMetadata after =
      GenericStateCheckedReadTrace.planReadMetadata before ++
        (effectReadChunkWithPagedMarkers before.pagedBindings
          (.writeMap name keyTy valueTy key value) before.reads.length).map
          GenericStateCheckedReadTrace.readMetadata := by
  obtain ⟨reads, _⟩ := appendEffectWithActivity_boundPagedMapWrite_plan_shape
    state name keyTy valueTy key value guard before after bound accepted
  have bindingFound : ∃ binding,
      before.pagedBindings.find? (fun binding => binding.pages == name) = some binding := by
    cases result : before.pagedBindings.find? (fun binding => binding.pages == name) with
    | none => exact False.elim (bound result)
    | some binding =>
      refine ⟨binding, ?_⟩
      simpa using result
  rcases bindingFound with ⟨binding, found⟩
  change after.reads.map GenericStateCheckedReadTrace.readMetadata = _
  rw [reads]
  simp [GenericStateCheckedReadTrace.planReadMetadata,
    effectReadChunkWithPagedMarkers, GenericStateCheckedReadTrace.effectReadChunk,
    boundPagedMarkerReadChunk, GenericStateCheckedReadTrace.readMetadata,
    found, pagedMarkerName]

private theorem appendEffectWithActivity_read_metadata_with_paged_markers
    (state : List StateDecl) (bindings : List PagedOpaqueBinding)
    (effect : Effect) (guard : Option (Expr .bool)) (before after : Impact.Plan)
    (bindingsStable : before.pagedBindings = bindings)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffect guard effect)
    (accepted : Impact.appendEffectWithActivity state effect guard before = .ok after) :
    GenericStateCheckedReadTrace.planReadMetadata after =
      GenericStateCheckedReadTrace.planReadMetadata before ++
        (effectReadChunkWithPagedMarkers bindings effect before.reads.length).map
          GenericStateCheckedReadTrace.readMetadata := by
  cases effect with
  | writeMap name keyTy valueTy key value =>
    cases found : bindings.find? (fun binding => binding.pages == name) with
    | some _ =>
      have boundBefore : before.pagedBindings.find?
          (fun binding => binding.pages == name) ≠ none := by
        rw [bindingsStable, found]
        simp
      simpa [bindingsStable] using appendEffectWithActivity_boundPagedMapWrite_read_metadata
        state name keyTy valueTy key value guard before after boundBefore accepted
    | none =>
      have noPagedBinding : before.pagedBindings.find?
          (fun binding => binding.pages == name) = none := by
        rw [bindingsStable]
        exact found
      have ordinary := GenericStateCheckedReadTrace.appendEffectWithActivity_guarded_read_chunk
        state (.writeMap name keyTy valueTy key value) guard scope before after
        (by simpa [GenericStateCheckedReadTrace.MapWriteTargetDisjoint,
          GuardedEffectPrefix.ReadTraceNoPagedMapWrite] using noPagedBinding) accepted
      simpa [effectReadChunkWithPagedMarkers, GenericStateCheckedReadTrace.effectReadChunk,
        boundPagedMarkerReadChunk, GenericStateCheckedReadTrace.readMetadata,
        found] using ordinary
  | _ =>
    have ordinary := GenericStateCheckedReadTrace.appendEffectWithActivity_guarded_read_chunk
      state _ guard scope before after
      (by simp [GenericStateCheckedReadTrace.MapWriteTargetDisjoint,
        GuardedEffectPrefix.ReadTraceNoPagedMapWrite]) accepted
    simpa [effectReadChunkWithPagedMarkers, GenericStateCheckedReadTrace.effectReadChunk,
      boundPagedMarkerReadChunk, GenericStateCheckedReadTrace.readMetadata] using ordinary

private theorem appendEffectWithActivity_pagedBindings_with_paged_markers
    (state : List StateDecl) (bindings : List PagedOpaqueBinding)
    (effect : Effect) (guard : Option (Expr .bool)) (before after : Impact.Plan)
    (bindingsStable : before.pagedBindings = bindings)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffect guard effect)
    (accepted : Impact.appendEffectWithActivity state effect guard before = .ok after) :
    after.pagedBindings = before.pagedBindings := by
  cases effect with
  | writeMap name keyTy valueTy key value =>
    cases found : bindings.find? (fun binding => binding.pages == name) with
    | some _ =>
      have boundBefore : before.pagedBindings.find?
          (fun binding => binding.pages == name) ≠ none := by
        rw [bindingsStable, found]
        simp
      exact (appendEffectWithActivity_boundPagedMapWrite_plan_shape
        state name keyTy valueTy key value guard before after boundBefore accepted).2
    | none =>
      have noPagedBinding : before.pagedBindings.find?
          (fun binding => binding.pages == name) = none := by
        rw [bindingsStable]
        exact found
      exact GuardedEffectPrefix.appendEffectWithActivity_pagedBindings
        state (.writeMap name keyTy valueTy key value) guard before after
        (GenericStateCheckedReadTrace.guardedScalarReadEffect_prefixScope scope)
        (by simpa [GuardedEffectPrefix.ReadTraceNoPagedMapWrite] using noPagedBinding)
        accepted
  | _ =>
    exact GuardedEffectPrefix.appendEffectWithActivity_pagedBindings
      state _ guard before after
      (GenericStateCheckedReadTrace.guardedScalarReadEffect_prefixScope scope)
      (by simp [GuardedEffectPrefix.ReadTraceNoPagedMapWrite]) accepted

private theorem trace_guarded_read_metadata_with_paged_markers (state : List StateDecl)
    (guards : List (Option (Expr .bool))) (items : List (Effect × Nat))
    (initial result : Impact.Plan) (offsets : List Nat)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffects guards items)
    (trace : Impact.GuardedEffectTrace state guards items initial result offsets) :
    GenericStateCheckedReadTrace.planReadMetadata result =
      GenericStateCheckedReadTrace.planReadMetadata initial ++
        (readChunksWithPagedMarkers initial.pagedBindings (items.map Prod.fst)
          initial.reads.length).flatten := by
  induction items generalizing initial result offsets with
  | nil =>
    cases trace
    simp [readChunksWithPagedMarkers]
  | cons item rest ih =>
    cases trace with
    | cons step tail =>
      rename_i middle offsets
      have headScope : GenericStateCheckedReadTrace.GuardedScalarReadEffect
          (guards[item.2]?.getD none) item.1 := by
        apply scope
        simp
      have tailScope : GenericStateCheckedReadTrace.GuardedScalarReadEffects guards rest := by
        intro next member
        apply scope next
        simp [member]
      have resultReads := appendEffectWithActivity_read_metadata_with_paged_markers
        state initial.pagedBindings item.1 (guards[item.2]?.getD none) initial middle
        rfl headScope step
      have middleBindings := appendEffectWithActivity_pagedBindings_with_paged_markers
        state initial.pagedBindings item.1 (guards[item.2]?.getD none) initial middle
        rfl headScope step
      have tailReads := ih middle result offsets tailScope tail
      rw [middleBindings] at tailReads
      have ordinal : middle.reads.length = initial.reads.length +
          (effectReadChunkWithPagedMarkers initial.pagedBindings item.1
            initial.reads.length).length := by
        have lengths := congrArg List.length resultReads
        simpa [GenericStateCheckedReadTrace.planReadMetadata,
          GenericStateCheckedReadTrace.readMetadata, List.length_append] using lengths
      rw [tailReads, resultReads, ordinal]
      simp [readChunksWithPagedMarkers, List.flatten_cons, List.append_assoc]

/-- Accepted lowering keeps every ordinary source read in order and inserts
the generated marker descriptors at bound page writes. The exact suffix stays
available to source-read candidate checking without a global write exclusion. -/
theorem lower_read_metadata_with_paged_markers (state : List StateDecl)
    (entry : Entrypoint) (plan : Impact.Plan)
    (accepted : Impact.lower state entry = .ok plan)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffects
      entry.effectGuards entry.effects.zipIdx) :
    ∃ inputPlan,
      Impact.publicInputPlan entry.circuit.inputs
        {pagedBindings := entry.pagedBindings} = .ok inputPlan ∧
      GenericStateCheckedReadTrace.planReadMetadata plan =
        GenericStateCheckedReadTrace.planReadMetadata inputPlan ++
          (readChunksWithPagedMarkers inputPlan.pagedBindings entry.effects
            inputPlan.reads.length).flatten := by
  obtain ⟨boundaries, inputPlan, lowered, prefixAccepted, trace⟩ :=
    GenericStateAdmission.lower_guarded_trace state entry plan accepted
  have zippedEffects : (entry.effects.zipIdx).map Prod.fst = entry.effects := by
    induction entry.effects with
    | nil => rfl
    | cons effect rest ih => simp
  exact ⟨inputPlan, prefixAccepted, by
    simpa [zippedEffects] using trace_guarded_read_metadata_with_paged_markers
      state entry.effectGuards entry.effects.zipIdx inputPlan plan boundaries
      scope trace⟩

end Noctium.Verification.GenericStateGuardTape
