import Noctium.Verification.GenericStateConverseEffectStep
import Noctium.Verification.GuardedEffectEvaluation
import Noctium.Verification.GuardedPlanAssertions

namespace Noctium.Verification.GenericStateConverseEffectFold
open Backend NativeRelation NativeState ScalarNormalization
open GenericStatePrefixEnvironment GenericStateEffectValidation GenericStateCheckedReadTrace
open GuardedEffectEvaluation
open ScalarGuardedPlanAdmission (ScalarEffect)
open ScalarSourceReadTape
  (sourceReadInputs sourceReadInputs_cons_absence)
open ScalarCellEffectEvaluation (ReadCandidates)

private theorem source_assertion_chunk (ctx : EvalContext) (state : List StateDecl)
    (types nextTypes : TypeEnv) (complete : EvalEnv)
    (guards : List (Option (Expr .bool)))
    (item : Effect × Nat)
    (rest : List (Effect × Nat)) (ordinal : Nat) (before middle after : SourceEffects.Frame)
    (entries : List (Impact.Read × Scalar))
    (unguarded : guards[item.2]?.getD none = none)
    (validated : EffectValidation state types item.1 nextTypes)
    (stepped : GuardedSourceEffects.step ctx (guards[item.2]?.getD none) item.1 before = .ok middle)
    (recorded : sourceReadInputs ctx guards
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
      sourceReadInputs_cons_absence ctx guards name keyTy key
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
    (ordinalMatches : ordinal = beforePlan.reads.length)
    (recorded : sourceReadInputs ctx entry.effectGuards items ordinal before =
      .ok (entries, after))
    (candidates : ReadCandidates complete entries)
    (agrees : AgreesOnTypes types before.1 complete)
    (encoded : GenericStateEncoding.encodeState state before.2 = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length ≤ Backend.Impact.rootSegmentLength)
    (modulus : ctx.modulus = Field.modulus) :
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
        ScalarSourceReadTape.sourceReadInputs_cons_inversion
          ctx entry.effectGuards item rest ordinal before after entries recorded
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
      obtain ⟨activity, segment, nextSlots, nextReads, evaluated, nativeRun, nextEncoded, nextAgrees⟩ :=
        GenericStateConverseEffectStep.source_effect_native ctx state _ _ item.1
          (entry.effectGuards[item.2]?.getD none) before.1 complete before.2 middle slots reads
          start middlePlan typed guardValid (admitted item (by simp)) (scope item (by simp))
          sourceStep agrees matched compiled
          encoded distinct stateBound modulus
      rw [operationPrefix, List.drop_left] at evaluated
      have metadata := appendEffectWithActivity_guarded_read_chunk state
        item.1 (entry.effectGuards[item.2]?.getD none) headScope start middlePlan compiled
      have ordinalMatchesNext : nextOrdinal = middlePlan.reads.length := by
        have readCount := congrArg List.length metadata
        have headCount := congrArg List.length headMetadata
        simp only [planReadMetadata, List.length_append, List.length_map] at readCount
        simp only [List.length_map] at headCount
        rw [← ordinalMatches] at readCount
        omega
      obtain ⟨groups, finalSlots, finalReads, evaluatedTail, nativeTail, finalEncoded,
        finalAgrees, tailAssertions⟩ :=
        ih _ finalTypes middle after nextOrdinal remainder nextSlots nextReads validatedTail
          (fun found member => admitted found (List.mem_cons_of_mem _ member))
          (fun found member => scope found (List.mem_cons_of_mem _ member))
          ordinalMatchesNext recordedTail tailCandidates nextAgrees nextEncoded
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
          item rest ordinal before middle after entries unguarded typed
          sourceStep recorded candidates agrees
        have appended := GuardedPlanAssertions.appendEffectWithActivity_guarded_assertion_chunk
          state item.1 (entry.effectGuards[item.2]?.getD none) headScope start middlePlan compiled
        rw [unguarded, ← ordinalAtPlan] at appended
        apply tailAssertions alwaysActive ordinalMatchesNext
        intro assertion present
        rw [appended] at present
        rcases List.mem_append.mp present with original | emitted
        · exact beforeTruth assertion original
        · exact headTruth assertion emitted

end Noctium.Verification.GenericStateConverseEffectFold
