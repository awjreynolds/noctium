import Noctium.Verification.GenericStateConverseEffectStep
import Noctium.Verification.GuardedEffectEvaluation
import Noctium.Verification.GuardedPlanAssertions

namespace Noctium.Verification.GenericStateConverseEffectFold
open Backend NativeRelation NativeState ScalarNormalization
open GenericStatePrefixEnvironment GenericStateEffectValidation GenericStateCheckedReadTrace
open GuardedEffectEvaluation
open ScalarGuardedPlanAdmission (ScalarEffect)
open ScalarSourceReadTape
  (sourceReadInputsWithPagedMarkers sourceReadInputsWithPagedMarkers_cons_absence
    sourceReadInputsWithPagedMarkers_boundPagedMapWrite_cons_inversion
    sourceReadInputsWithPagedMarkers_boundPagedMapWrite_unguarded
    boundPagedMarker_candidate_eval)
open ScalarCellEffectEvaluation (ReadCandidates)

private theorem converse_bind_ok {α β : Type} {first : Except String α}
    {next : α → Except String β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem source_paged_marker_name_raw (ordinal : Nat) :
    ScalarSourceReadTape.boundPagedMarkerName ordinal =
      "_noctium_paged_marker_" ++ ordinal.repr := by
  change toString "_noctium_paged_marker_" ++ ordinal.repr =
    "_noctium_paged_marker_" ++ ordinal.repr
  rw [show toString "_noctium_paged_marker_" = "_noctium_paged_marker_" from rfl]

private theorem plan_paged_marker_name_raw (ordinal : Nat) :
    GenericStateGuardTape.pagedMarkerName ordinal =
      "_noctium_paged_marker_" ++ ordinal.repr := by
  change toString "_noctium_paged_marker_" ++ ordinal.repr =
    "_noctium_paged_marker_" ++ ordinal.repr
  rw [show toString "_noctium_paged_marker_" = "_noctium_paged_marker_" from rfl]

private theorem append_effect_paged_bindings_with_markers (state : List StateDecl)
    (bindings : List PagedOpaqueBinding) (effect : Effect)
    (guard : Option (Expr .bool)) (before after : Impact.Plan)
    (bindingsStable : before.pagedBindings = bindings)
    (scope : GuardedScalarReadEffect guard effect)
    (accepted : Impact.appendEffectWithActivity state effect guard before = .ok after) :
    after.pagedBindings = before.pagedBindings := by
  cases effect with
  | writeMap name keyTy valueTy key value =>
    cases bindingAt : bindings.find? (fun binding => binding.pages == name) with
    | none =>
      have noPagedBinding : before.pagedBindings.find?
          (fun binding => binding.pages == name) = none := by
        rw [bindingsStable]
        exact bindingAt
      exact GuardedEffectPrefix.appendEffectWithActivity_pagedBindings
        state (.writeMap name keyTy valueTy key value) guard before after
        (guardedScalarReadEffect_prefixScope scope)
        (by simpa [MapWriteTargetDisjoint,
          GuardedEffectPrefix.ReadTraceNoPagedMapWrite] using noPagedBinding)
        accepted
    | some binding =>
      have bound : before.pagedBindings.find?
          (fun candidate => candidate.pages == name) ≠ none := by
        rw [bindingsStable, bindingAt]
        simp
      cases guard with
      | none | some _ =>
        unfold Impact.appendEffectWithActivity at accepted
        simp only [converse_bind_ok] at accepted
        rcases accepted with ⟨lowered, loweredAccepted, raw, rawAccepted, wrapperAccepted⟩
        have loweredShape : ∃ loweredKey loweredValue,
            lowered = .writeMap name keyTy valueTy loweredKey loweredValue := by
          simp only [Pure.pure, Except.pure] at loweredAccepted
          cases loweredAccepted
          exact ⟨_, _, rfl⟩
        obtain ⟨loweredKey, loweredValue, rfl⟩ := loweredShape
        obtain ⟨_, _, _, _, _, _, _, _, _, bindingShape, _⟩ :=
          Impact.appendEffect_pagedMapWrite_operation_shape state name keyTy valueTy
            loweredKey loweredValue before raw bound rawAccepted
        have wrapperBindings : after.pagedBindings = raw.pagedBindings := by
          have projected := congrArg (Except.map Impact.Plan.pagedBindings) wrapperAccepted
          cases activity : before.activityGuards <;>
            simp [activity, Pure.pure, Except.pure, Except.map] at projected
          all_goals exact projected.symm
        exact wrapperBindings.trans bindingShape
  | _ =>
    exact GuardedEffectPrefix.appendEffectWithActivity_pagedBindings
      state _ guard before after (guardedScalarReadEffect_prefixScope scope)
      (by simp [MapWriteTargetDisjoint, GuardedEffectPrefix.ReadTraceNoPagedMapWrite])
      accepted

private theorem append_effect_read_metadata_with_markers (state : List StateDecl)
    (bindings : List PagedOpaqueBinding) (effect : Effect)
    (guard : Option (Expr .bool)) (before after : Impact.Plan)
    (bindingsStable : before.pagedBindings = bindings)
    (scope : GuardedScalarReadEffect guard effect)
    (accepted : Impact.appendEffectWithActivity state effect guard before = .ok after) :
    planReadMetadata after = planReadMetadata before ++
      (GenericStateGuardTape.effectReadChunkWithPagedMarkers bindings effect
        before.reads.length).map readMetadata := by
  cases effect with
  | writeMap name keyTy valueTy key value =>
    cases bindingAt : bindings.find? (fun binding => binding.pages == name) with
    | none =>
      have noPagedBinding : before.pagedBindings.find?
          (fun binding => binding.pages == name) = none := by
        rw [bindingsStable]
        exact bindingAt
      have ordinary := appendEffectWithActivity_guarded_read_chunk state
        (.writeMap name keyTy valueTy key value) guard scope before after
        (by simpa [MapWriteTargetDisjoint,
          GuardedEffectPrefix.ReadTraceNoPagedMapWrite] using noPagedBinding) accepted
      simpa [GenericStateGuardTape.effectReadChunkWithPagedMarkers,
        GenericStateCheckedReadTrace.effectReadChunk,
        GenericStateGuardTape.boundPagedMarkerReadChunk,
        GenericStateCheckedReadTrace.readMetadata, bindingAt] using ordinary
    | some _ =>
      have bound : before.pagedBindings.find?
          (fun binding => binding.pages == name) ≠ none := by
        rw [bindingsStable, bindingAt]
        simp
      simpa [bindingsStable] using
        GenericStateGuardTape.appendEffectWithActivity_boundPagedMapWrite_read_metadata
          state name keyTy valueTy key value guard before after bound accepted
  | _ =>
    have ordinary := appendEffectWithActivity_guarded_read_chunk state _ guard scope
      before after (by simp [MapWriteTargetDisjoint,
        GuardedEffectPrefix.ReadTraceNoPagedMapWrite]) accepted
    simpa [GenericStateGuardTape.effectReadChunkWithPagedMarkers,
      GenericStateCheckedReadTrace.effectReadChunk,
      GenericStateGuardTape.boundPagedMarkerReadChunk,
      GenericStateCheckedReadTrace.readMetadata] using ordinary

private theorem unguarded_assertion_chunk_eq_guard_chunk (effect : Effect) (ordinal : Nat)
    (scope : GuardedScalarReadEffect none effect) :
    GuardedPlanAssertions.guardedEffectAssertionChunk none effect ordinal =
      GenericStateGuardTape.effectGuardChunk effect ordinal := by
  cases scope with
  | unguarded scalar =>
    cases scalar <;> rfl

private theorem unguarded_marker_guard_chunk_eq_assertions (bindings : List PagedOpaqueBinding)
    (effect : Effect) (ordinal : Nat) (scope : GuardedScalarReadEffect none effect)
    (noPagedWrite : MapWriteTargetDisjoint bindings effect) :
    GenericStateGuardTape.effectGuardChunkWithPagedMarkers bindings effect ordinal =
      GuardedPlanAssertions.guardedEffectAssertionChunk none effect ordinal := by
  have markerChunk := GenericStateGuardTape.effectGuardChunkWithPagedMarkers_noPagedMapWrite
    bindings effect ordinal noPagedWrite
  have assertionChunk := unguarded_assertion_chunk_eq_guard_chunk effect ordinal scope
  exact markerChunk.trans assertionChunk.symm

private theorem append_effect_guard_chunk_with_markers (state : List StateDecl)
    (bindings : List PagedOpaqueBinding) (effect : Effect)
    (guard : Option (Expr .bool)) (before after : Impact.Plan)
    (bindingsStable : before.pagedBindings = bindings)
    (guardNone : guard = none)
    (scope : GuardedScalarReadEffect guard effect)
    (accepted : Impact.appendEffectWithActivity state effect guard before = .ok after) :
    after.guards = before.guards ++
      GenericStateGuardTape.effectGuardChunkWithPagedMarkers bindings effect
        before.reads.length := by
  subst guard
  cases effect with
  | writeMap name keyTy valueTy key value =>
    cases bindingAt : bindings.find? (fun binding => binding.pages == name) with
    | none =>
      have noPagedBinding : before.pagedBindings.find?
          (fun binding => binding.pages == name) = none := by
        rw [bindingsStable]
        exact bindingAt
      have ordinary := GuardedPlanAssertions.appendEffectWithActivity_guarded_assertion_chunk
        state (.writeMap name keyTy valueTy key value) none scope before after
        (by simpa [MapWriteTargetDisjoint,
          GuardedEffectPrefix.ReadTraceNoPagedMapWrite] using noPagedBinding) accepted
      have noPagedWrite : GuardedEffectPrefix.ReadTraceNoPagedMapWrite bindings
          (.writeMap name keyTy valueTy key value) := by
        simpa [GuardedEffectPrefix.ReadTraceNoPagedMapWrite] using bindingAt
      have markerChunk := unguarded_marker_guard_chunk_eq_assertions bindings
        (.writeMap name keyTy valueTy key value) before.reads.length scope noPagedWrite
      rw [markerChunk]
      exact ordinary
    | some binding =>
      have bound : before.pagedBindings.find?
          (fun candidate => candidate.pages == name) ≠ none := by
        rw [bindingsStable, bindingAt]
        simp
      unfold Impact.appendEffectWithActivity at accepted
      simp only [converse_bind_ok] at accepted
      rcases accepted with ⟨lowered, loweredAccepted, raw, rawAccepted, wrapperAccepted⟩
      have loweredShape : ∃ loweredKey loweredValue,
          lowered = .writeMap name keyTy valueTy loweredKey loweredValue := by
        simp only [Pure.pure, Except.pure] at loweredAccepted
        cases loweredAccepted
        exact ⟨_, _, rfl⟩
      obtain ⟨loweredKey, loweredValue, rfl⟩ := loweredShape
      have wrapperGuards : after.guards = raw.guards := by
        have projected := congrArg (Except.map Impact.Plan.guards) wrapperAccepted
        cases activity : before.activityGuards <;>
          simp [activity, Pure.pure, Except.pure, Except.map] at projected
        all_goals exact projected.symm
      have rawTape := GenericStateGuardTape.appendEffect_boundPagedMapWrite_tape_chunks
        state name keyTy valueTy loweredKey loweredValue before raw bound rawAccepted
      rw [wrapperGuards, rawTape.2, bindingsStable]
      rfl
  | _ =>
    have ordinary := GuardedPlanAssertions.appendEffectWithActivity_guarded_assertion_chunk
      state _ none scope before after
      (by
        cases scope with
        | unguarded scalar => cases scalar <;> simp [MapWriteTargetDisjoint,
            GuardedEffectPrefix.ReadTraceNoPagedMapWrite]) accepted
    have markerChunk := unguarded_marker_guard_chunk_eq_assertions bindings _
      before.reads.length scope
      (by
        cases scope with
        | unguarded scalar => cases scalar <;> simp [MapWriteTargetDisjoint,
            GuardedEffectPrefix.ReadTraceNoPagedMapWrite])
    rw [markerChunk]
    exact ordinary

private theorem source_assertion_chunk (ctx : EvalContext) (state : List StateDecl)
    (types nextTypes : TypeEnv) (complete : EvalEnv)
    (guards : List (Option (Expr .bool))) (bindings : List PagedOpaqueBinding)
    (item : Effect × Nat)
    (rest : List (Effect × Nat)) (ordinal : Nat) (before middle after : SourceEffects.Frame)
    (entries : List (Impact.Read × Scalar))
    (unguarded : guards[item.2]?.getD none = none)
    (validated : EffectValidation state types item.1 nextTypes)
    (stepped : GuardedSourceEffects.step ctx (guards[item.2]?.getD none) item.1 before = .ok middle)
    (recorded : sourceReadInputsWithPagedMarkers ctx guards bindings
      (item :: rest) ordinal before = .ok (entries, after))
    (candidates : ReadCandidates complete entries)
    (agrees : AgreesOnTypes types before.1 complete) :
    ∀ assertion ∈ GuardedPlanAssertions.guardedEffectAssertionChunk none item.1 ordinal,
      assertion.eval ctx complete = .ok true := by
  rcases item with ⟨effect, index⟩
  rw [unguarded, GuardedSourceEffects.step_unguarded] at stepped
  cases validated with
  | readCell | readMap | writeCell | writeMap =>
    intro assertion member
    exact False.elim (List.not_mem_nil member)
  | @require required valid =>
    obtain ⟨holds, _⟩ := GenericStateConverseRequire.source_require_true
      ctx before.1 before.2 required middle stepped
    intro assertion member
    have same : assertion = required := List.mem_singleton.mp member
    subst assertion
    rw [← eval_scoped types before.1 complete agrees ctx stateEffectCaps required valid]
    exact holds
  | @requireAbsent name keyTy key valueTy declared valid =>
    let read : Impact.Read := {name := "_noctium_absence_" ++ toString ordinal, ty := .bool}
    have member : (read, zero) ∈ entries :=
      sourceReadInputsWithPagedMarkers_cons_absence ctx guards bindings name keyTy key
        index ordinal rest before after entries unguarded recorded
    obtain ⟨support, lookup⟩ := candidates (read, zero) member
    have found : complete.lookup read.name = some (Value.pack .bool false) := by
      cases support
      simpa [read, GenericStateInputValues.sourceValue, zero] using lookup
    intro assertion selected
    have same : assertion = .eq (.ref read.name : Expr .bool) (.bool false) :=
      List.mem_singleton.mp selected
    subst assertion
    simp [Expr.eval, found, canonical_eq]
    rfl

/-- The recorded guarded source steps drive the corresponding emitted chunks.
Each chunk advances the native VM to the encoding of the same source frame. -/
theorem source_effects_native (ctx : EvalContext) (state : List StateDecl) (entry : Entrypoint)
    (items : List (Effect × Nat)) (types finalTypes : TypeEnv)
    (before after : SourceEffects.Frame) (ordinal : Nat) (entries : List (Impact.Read × Scalar))
    (complete : EvalEnv) (slots : List Slot) (reads : List Cell)
    (beforePlan afterPlan : Impact.Plan) (offsets : List Nat) (chunks : List (List Impact.Op))
    (validated : GuardValidatedEffects state entry types items finalTypes)
    (compiled : GuardedEffectOperationChunks state entry.effectGuards items beforePlan afterPlan offsets chunks)
    (admitted : ∀ item ∈ items, ScalarEffect state item.1)
    (scope : GuardedScalarReadEffects entry.effectGuards items)
    (entryBindings : ctx.pagedBindings = entry.pagedBindings)
    (bindingsStable : beforePlan.pagedBindings = entry.pagedBindings)
    (ordinalMatches : ordinal = beforePlan.reads.length)
    (recorded : sourceReadInputsWithPagedMarkers ctx entry.effectGuards
      entry.pagedBindings items ordinal before = .ok (entries, after))
    (candidates : ReadCandidates complete entries)
    (agrees : AgreesOnTypes types before.1 complete)
    (encoded : GenericStateEncoding.encodeState state before.2 = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length < Field.modulus) (modulus : ctx.modulus = Field.modulus) :
    ∃ groups finalSlots finalReads,
      (items.zip chunks).mapM (fun (item, chunk) =>
        GuardedPlanExecution.evalChunk ctx complete (entry.effectGuardAt item.2) chunk) = .ok groups ∧
      GenericStateVM.RunsChunks (groups.map Prod.snd) ⟨[.vector slots], reads⟩
        ⟨[.vector finalSlots], finalReads⟩ ∧
      GenericStateEncoding.encodeState state after.2 = some finalSlots ∧
      AgreesOnTypes finalTypes after.1 complete ∧
      (entry.effectGuards.all Option.isNone = true → ordinal = beforePlan.reads.length →
        (∀ assertion ∈ beforePlan.guards, assertion.eval ctx complete = .ok true) →
        ∀ assertion ∈ afterPlan.guards, assertion.eval ctx complete = .ok true) := by
  induction compiled generalizing types finalTypes before after ordinal entries slots reads with
  | nil _ =>
    cases validated
    change Except.ok ([], before) = .ok (entries, after) at recorded
    cases recorded
    exact ⟨[], slots, reads, rfl, .nil _, encoded, agrees, fun _ _ holds => holds⟩
  | @cons item rest start middlePlan result offsets chunk chunks compiled operationPrefix tail ih =>
    cases validated with
    | cons typed guardValid validatedTail =>
      obtain ⟨middle, head, remainder, nextOrdinal, sourceStep, ordinalStep, recordedTail,
        entryShape, headMetadata, _, headValue⟩ :=
        ScalarSourceReadTape.sourceReadInputsWithPagedMarkers_cons_inversion
          ctx entry.effectGuards entry.pagedBindings item rest ordinal before after entries recorded
      have headCandidates : ReadCandidates complete head := by
        intro record member
        apply candidates record
        rw [entryShape]
        exact List.mem_append_left _ member
      have tailCandidates : ReadCandidates complete remainder := by
        intro record member
        apply candidates record
        rw [entryShape]
        exact List.mem_append_right _ member
      have matched := GenericStateConverseSource.source_head_candidate_agreement
        item.1 middle head complete headValue headCandidates
      have headScope : GuardedScalarReadEffect
          (entry.effectGuards[item.2]?.getD none) item.1 := scope item (by simp)
      have planBindings : start.pagedBindings = ctx.pagedBindings :=
        bindingsStable.trans entryBindings.symm
      have markerValues :
          GenericStateConverseEffectStep.PagedMarkerAgrees item.1 entry.pagedBindings
            start.reads.length ctx complete := by
        cases effect : item.1 with
        | writeMap name keyTy valueTy key value =>
          have itemShape : item = (.writeMap name keyTy valueTy key value, item.2) :=
            Prod.ext effect rfl
          have recordedWrite : sourceReadInputsWithPagedMarkers ctx entry.effectGuards
              entry.pagedBindings ((.writeMap name keyTy valueTy key value, item.2) :: rest)
              ordinal before = .ok (entries, after) := by
            rw [← itemShape]
            exact recorded
          intro binding member pageMatch
          have bindingFound : (entry.pagedBindings.find?
              (fun candidate => candidate.pages == name)).isSome := by
            apply List.find?_isSome.mpr
            exact ⟨binding, member, by simp [pageMatch]⟩
          cases found : entry.pagedBindings.find?
              (fun candidate => candidate.pages == name) with
          | none => simp [found] at bindingFound
          | some markerBinding =>
            have contextMember : markerBinding ∈ ctx.pagedBindings := by
              rw [entryBindings]
              exact List.mem_of_find?_eq_some found
            have pagesMatch : markerBinding.pages = name :=
              beq_iff_eq.mp (List.find?_some
                (p := fun candidate : PagedOpaqueBinding => candidate.pages == name) found)
            have unguarded :=
              ScalarSourceReadTape.sourceReadInputsWithPagedMarkers_boundPagedMapWrite_unguarded
                ctx entry.effectGuards entry.pagedBindings markerBinding name keyTy valueTy
                key value item.2 ordinal rest before after entries found contextMember
                recordedWrite
            obtain ⟨_, _, _, _, entriesShape, _⟩ :=
              ScalarSourceReadTape.sourceReadInputsWithPagedMarkers_boundPagedMapWrite_cons_inversion
                ctx entry.effectGuards entry.pagedBindings markerBinding name keyTy valueTy
                key value item.2 ordinal rest before after entries found contextMember pagesMatch
                unguarded recordedWrite
            have markerMember :
                ({name := ScalarSourceReadTape.boundPagedMarkerName ordinal,
                  ty := .bool}, zero) ∈ entries := by
              rw [entriesShape]
              simp
            have candidateMarkerName : ScalarSourceReadTape.boundPagedMarkerName ordinal =
                "_noctium_paged_marker_" ++ start.reads.length.repr := by
              have ordinalName := congrArg
                (fun count => "_noctium_paged_marker_" ++ count.repr) ordinalMatches
              calc
                ScalarSourceReadTape.boundPagedMarkerName ordinal =
                    "_noctium_paged_marker_" ++ ordinal.repr :=
                  source_paged_marker_name_raw ordinal
                _ = "_noctium_paged_marker_" ++ start.reads.length.repr := by
                  exact ordinalName
            rw [← candidateMarkerName]
            exact ScalarSourceReadTape.boundPagedMarker_candidate_eval ctx complete entries
              ordinal candidates markerMember modulus
        | _ => trivial
      obtain ⟨activity, segment, nextSlots, nextReads, evaluated, nativeRun, nextEncoded, nextAgrees⟩ :=
        GenericStateConverseEffectStep.source_effect_native ctx state _ _ item.1
          (entry.effectGuards[item.2]?.getD none) before.1 complete before.2 middle slots reads
          start middlePlan typed guardValid (admitted item (by simp)) (scope item (by simp))
          sourceStep agrees matched compiled planBindings
          (by simpa [entryBindings] using markerValues)
          encoded distinct stateBound modulus
      rw [operationPrefix, List.drop_left] at evaluated
      have nextBindingsStable : middlePlan.pagedBindings = entry.pagedBindings := by
        have stableStep := append_effect_paged_bindings_with_markers state entry.pagedBindings
          item.1 (entry.effectGuards[item.2]?.getD none) start middlePlan
          bindingsStable headScope compiled
        exact stableStep.trans bindingsStable
      have metadata := append_effect_read_metadata_with_markers state entry.pagedBindings
        item.1 (entry.effectGuards[item.2]?.getD none) start middlePlan
        bindingsStable headScope compiled
      have ordinalMatchesNext : nextOrdinal = middlePlan.reads.length := by
        have readCount := congrArg List.length metadata
        have headCount := congrArg List.length headMetadata
        simp only [planReadMetadata, List.length_append, List.length_map] at readCount
        simp only [List.length_map, ScalarSourceReadTape.effectReadChunkWithPagedMarkers] at headCount
        rw [← ordinalMatches] at readCount
        omega
      obtain ⟨groups, finalSlots, finalReads, evaluatedTail, nativeTail, finalEncoded,
        finalAgrees, tailAssertions⟩ :=
        ih _ finalTypes middle after nextOrdinal remainder nextSlots nextReads validatedTail
          (fun found member => admitted found (List.mem_cons_of_mem _ member))
          (fun found member => scope found (List.mem_cons_of_mem _ member))
          nextBindingsStable ordinalMatchesNext
          recordedTail tailCandidates nextAgrees nextEncoded
      have evaluatedHead : GuardedPlanExecution.evalChunk ctx complete
          (entry.effectGuardAt item.2) chunk = .ok (activity, segment) := by
        simpa [Entrypoint.effectGuardAt] using evaluated
      refine ⟨(activity, segment) :: groups, finalSlots, finalReads, ?_,
        .cons segment (groups.map Prod.snd) _ _ _ nativeRun nativeTail, finalEncoded, finalAgrees, ?_⟩
      · simp [List.zip_cons_cons, List.mapM_cons, evaluatedHead, evaluatedTail,
          bind, pure, Except.bind, Except.pure]
      · intro alwaysActive ordinalAtPlan beforeTruth
        have headScope := scope item (by simp)
        have unguarded := GuardedEffectEvaluation.all_none_guard_at
          entry.effectGuards alwaysActive item.2
        have headTruth := source_assertion_chunk ctx state _ _ complete entry.effectGuards
          entry.pagedBindings item rest ordinal before middle after entries unguarded typed
          sourceStep recorded candidates agrees
        have guardNone : entry.effectGuards[item.2]?.getD none = none := unguarded
        have appended := append_effect_guard_chunk_with_markers state entry.pagedBindings
          item.1 (entry.effectGuards[item.2]?.getD none) start middlePlan
          bindingsStable guardNone headScope compiled
        rw [← ordinalAtPlan] at appended
        apply tailAssertions alwaysActive ordinalMatchesNext
        intro assertion present
        rw [appended] at present
        rcases List.mem_append.mp present with original | emitted
        · exact beforeTruth assertion original
        · have markerChunkTruth : ∀ assertion ∈
              (GenericStateGuardTape.effectGuardChunkWithPagedMarkers entry.pagedBindings
                item.1 ordinal), assertion.eval ctx complete = .ok true := by
            have scopeNone : GuardedScalarReadEffect none item.1 := by
              simpa [unguarded] using headScope
            cases effect : item.1 with
            | writeMap name keyTy valueTy key value =>
              cases bindingAt : entry.pagedBindings.find?
                  (fun binding => binding.pages == name) with
              | none =>
                have sourceChunkTruth : ∀ assertion ∈
                    GuardedPlanAssertions.guardedEffectAssertionChunk none item.1 ordinal,
                    assertion.eval ctx complete = .ok true := headTruth
                have noPagedWrite : MapWriteTargetDisjoint entry.pagedBindings item.1 := by
                  rw [effect]
                  simp [MapWriteTargetDisjoint, GuardedEffectPrefix.ReadTraceNoPagedMapWrite,
                    bindingAt]
                have scopeWrite : GuardedScalarReadEffect none
                    (.writeMap name keyTy valueTy key value) := by
                  simpa [effect] using scopeNone
                have markerChunk := unguarded_marker_guard_chunk_eq_assertions
                  entry.pagedBindings (.writeMap name keyTy valueTy key value) ordinal
                  scopeWrite (by
                    simp [MapWriteTargetDisjoint, GuardedEffectPrefix.ReadTraceNoPagedMapWrite,
                      bindingAt])
                intro assertion selected
                rw [markerChunk] at selected
                exact sourceChunkTruth assertion (by simpa only [← effect] using selected)
              | some binding =>
                have bindingMember : binding ∈ entry.pagedBindings :=
                  List.mem_of_find?_eq_some bindingAt
                have contextMember : binding ∈ ctx.pagedBindings := by
                  rw [entryBindings]
                  exact bindingMember
                have pageMatch : binding.pages = name :=
                  beq_iff_eq.mp (List.find?_some
                    (p := fun candidate : PagedOpaqueBinding => candidate.pages == name)
                    bindingAt)
                have markerValuesWrite :
                    GenericStateConverseEffectStep.PagedMarkerAgrees
                      (.writeMap name keyTy valueTy key value) entry.pagedBindings
                      start.reads.length ctx complete := by
                  simpa [effect] using markerValues
                have markerEval := markerValuesWrite binding bindingMember pageMatch
                have markerEvalAtPlan : (Expr.cast .native
                    (.ref (GenericStateGuardTape.pagedMarkerName start.reads.length) : Expr .bool)
                    : Expr .native).eval ctx complete = .ok 0 := by
                  rw [plan_paged_marker_name_raw]
                  exact markerEval
                have markerNameEq : GenericStateGuardTape.pagedMarkerName ordinal =
                    GenericStateGuardTape.pagedMarkerName start.reads.length := by
                  simp [GenericStateGuardTape.pagedMarkerName, ordinalAtPlan]
                have markerEvalAtOrdinal : (Expr.cast .native
                    (.ref (GenericStateGuardTape.pagedMarkerName ordinal) : Expr .bool)
                    : Expr .native).eval ctx complete = .ok 0 := by
                  rw [markerNameEq]
                  exact markerEvalAtPlan
                have markerBoolean : (.ref (GenericStateGuardTape.pagedMarkerName ordinal)
                    : Expr .bool).eval ctx complete = .ok false := by
                  cases evaluated : (.ref (GenericStateGuardTape.pagedMarkerName ordinal)
                      : Expr .bool).eval ctx complete with
                  | error message =>
                    have castError : (Expr.cast .native
                        (.ref (GenericStateGuardTape.pagedMarkerName ordinal) : Expr .bool)
                        : Expr .native).eval ctx complete = .error message := by
                      simp [Expr.eval, evaluated, Ty.isBytes, Ty.isJubjub, Ty.isForeign,
                        bind, Bind.bind, Except.bind]
                    rw [castError] at markerEvalAtOrdinal
                    simp at markerEvalAtOrdinal
                  | ok value =>
                    have casted := ScalarNormalization.eval_cast_scalar ctx complete
                      (.ref (GenericStateGuardTape.pagedMarkerName ordinal) : Expr .bool)
                      ScalarType.bool ScalarType.native value evaluated
                    rw [casted] at markerEvalAtOrdinal
                    cases value with
                    | false => rfl
                    | true =>
                      have oneLt : 1 < ctx.modulus := by
                        rw [modulus]
                        exact Nat.lt_of_le_of_lt (by decide) ScalarPolicy.maxUint_lt_native
                      have impossible : ScalarNormalization.scalarCast ctx .native .native
                          (ScalarNormalization.number .bool true) ≠ .ok 0 := by
                        simp [ScalarNormalization.scalarCast, ScalarNormalization.number, oneLt]
                      exact False.elim (impossible markerEvalAtOrdinal)
                have bound : start.pagedBindings.find?
                    (fun candidate => candidate.pages == name) ≠ none := by
                  rw [bindingsStable, bindingAt]
                  simp
                have acceptedNone : Impact.appendEffectWithActivity state
                    (.writeMap name keyTy valueTy key value) none start = .ok middlePlan := by
                  simpa [effect, unguarded] using compiled
                unfold Impact.appendEffectWithActivity at acceptedNone
                simp only [converse_bind_ok] at acceptedNone
                rcases acceptedNone with
                  ⟨lowered, loweredAccepted, raw, rawAccepted, wrapperAccepted⟩
                have loweredShape : ∃ loweredKey loweredValue,
                    lowered = .writeMap name keyTy valueTy loweredKey loweredValue := by
                  simp only [Pure.pure, Except.pure] at loweredAccepted
                  cases loweredAccepted
                  exact ⟨_, _, rfl⟩
                obtain ⟨loweredKey, loweredValue, rfl⟩ := loweredShape
                have rawTape := GenericStateGuardTape.appendEffect_boundPagedMapWrite_tape_chunks
                  state name keyTy valueTy loweredKey loweredValue start raw bound rawAccepted
                obtain ⟨_, _, _, _, _, _, _, _, rawGuards, _, _⟩ :=
                  Impact.appendEffect_pagedMapWrite_operation_shape state name keyTy valueTy
                    loweredKey loweredValue start raw bound rawAccepted
                have rawChunkShape : GenericStateGuardTape.effectGuardChunkWithPagedMarkers
                    start.pagedBindings
                    (.writeMap name keyTy valueTy loweredKey loweredValue) start.reads.length =
                  [(.ref (GenericStateGuardTape.pagedMarkerName start.reads.length) : Expr .bool).eq
                    (.bool false)] := by
                  apply List.append_cancel_left
                  exact rawTape.2.symm.trans rawGuards
                have markerChunkShape :
                    GenericStateGuardTape.effectGuardChunkWithPagedMarkers entry.pagedBindings
                      item.1 ordinal =
                    [(.ref (GenericStateGuardTape.pagedMarkerName ordinal) : Expr .bool).eq
                      (.bool false)] := by
                  rw [effect, ← bindingsStable, ordinalMatches]
                  exact rawChunkShape
                intro assertion selected
                have selectedItem : assertion ∈
                    GenericStateGuardTape.effectGuardChunkWithPagedMarkers entry.pagedBindings
                      item.1 ordinal := by
                  simpa only [← effect] using selected
                rw [markerChunkShape] at selectedItem
                simp at selectedItem
                subst assertion
                simp [Expr.eval, markerBoolean]
                rfl
            | _ =>
              have sourceChunkTruth : ∀ assertion ∈
                  GuardedPlanAssertions.guardedEffectAssertionChunk none item.1 ordinal,
                  assertion.eval ctx complete = .ok true := headTruth
              have noPagedWrite : MapWriteTargetDisjoint entry.pagedBindings item.1 := by
                rw [effect]
                simp [MapWriteTargetDisjoint, GuardedEffectPrefix.ReadTraceNoPagedMapWrite]
              have markerChunk := unguarded_marker_guard_chunk_eq_assertions
                entry.pagedBindings item.1 ordinal scopeNone noPagedWrite
              intro assertion selected
              have selectedItem : assertion ∈
                  GenericStateGuardTape.effectGuardChunkWithPagedMarkers entry.pagedBindings
                    item.1 ordinal := by
                simpa only [← effect] using selected
              rw [markerChunk] at selectedItem
              exact sourceChunkTruth assertion selectedItem
          exact markerChunkTruth assertion emitted

end Noctium.Verification.GenericStateConverseEffectFold
