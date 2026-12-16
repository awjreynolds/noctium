import Noctium.Verification.GenericStateEffectStep
import Noctium.Verification.GenericStateReadCandidates
import Noctium.Verification.GuardedPlanActivity
import Noctium.Verification.GuardedPlanAssertions

namespace Noctium.Verification.GenericStateEffectFold
open Backend NativeRelation NativeState ScalarNormalization
open GenericStatePrefixEnvironment GenericStateEffectStep GenericStateEffectValidation
open GenericStateCheckedReadTrace GenericStateInputValues

private theorem guarded_fold_eq_sourceFold_all_none (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (items : List (Effect × Nat))
    (frame : SourceEffects.Frame)
    (allNone : ∀ item ∈ items, guards[item.2]?.getD none = none) :
    GuardedSourceEffects.fold ctx guards items frame =
      SourceEffects.fold ctx (items.map Prod.fst) frame := by
  induction items generalizing frame with
  | nil => rfl
  | cons item rest ih =>
    have headNone := allNone item (by simp)
    have tailNone : ∀ next ∈ rest, guards[next.2]?.getD none = none := by
      intro next member
      exact allNone next (by simp [member])
    have tailEq : GuardedSourceEffects.fold ctx guards rest =
        SourceEffects.fold ctx (List.map Prod.fst rest) := by
      funext current
      exact ih current tailNone
    calc
      GuardedSourceEffects.fold ctx guards (item :: rest) frame =
          (GuardedSourceEffects.step ctx (guards[item.2]?.getD none) item.1 frame).bind
            (GuardedSourceEffects.fold ctx guards rest) := by
        rw [GuardedSourceEffects.fold_cons]
      _ = (SourceEffects.step ctx item.1 frame).bind
          (SourceEffects.fold ctx (List.map Prod.fst rest)) := by
        rw [headNone, GuardedSourceEffects.step_unguarded]
        exact congrArg (fun tail => (SourceEffects.step ctx item.1 frame).bind tail) tailEq
      _ = SourceEffects.fold ctx (List.map Prod.fst (item :: rest)) frame := by
        simp only [List.map_cons, SourceEffects.fold_cons]

/-- Availability obligations follow the actual source state and compiler plan
through the effect sequence. The continuation is checked only after the
preceding source step and plan append succeed. -/
def EffectAvailability (ctx : EvalContext) (state : List StateDecl)
    (frame : SourceEffects.Frame) (before : Impact.Plan) :
    List (Effect × Nat) → Prop
  | [] => True
  | item :: rest =>
      SourceReadAvailable ctx frame.2 item.1 ∧
      SourceWriteAvailable ctx frame.2 before item.1 ∧
      ∀ nextFrame nextPlan,
        SourceEffects.step ctx item.1 frame = .ok nextFrame →
        Impact.appendEffectWithActivity state item.1 none before = .ok nextPlan →
        EffectAvailability ctx state nextFrame nextPlan rest

private theorem bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

/-- A checked native run ordered by the exact compiler trace produces the
original typed source fold and retains agreement on every newly bound read. -/
theorem checked_effects_fold (ctx : EvalContext) (state : List StateDecl)
    (items : List (Effect × Nat)) (types finalTypes : TypeEnv)
    (sourceEnv complete : EvalEnv) (current : LedgerState)
    (slots : List NativeState.Slot) (reads : List NativeState.Cell)
    (before plan : Impact.Plan) (offsets : List Nat) (chunks : List (List Impact.Op))
    (segments : List (List NativeState.Op)) (final : NativeState.Machine)
    (validated : ValidatedEffects state types (items.map Prod.fst) finalTypes)
    (availability : EffectAvailability ctx state (sourceEnv, current) before items)
    (compiled : GuardedEffectEvaluation.GuardedEffectOperationChunks state [] items
      before plan offsets chunks)
    (evaluated : chunks.mapM (fun chunk => chunk.mapM (GenericStateOps.evalOp ctx complete)) = .ok segments)
    (trace : GenericStateVM.RunsChunks segments ⟨[.vector slots], reads⟩ final)
    (operands : ∀ effect ∈ items.map Prod.fst, ScalarOperands effect)
    (candidates : ∀ effect ∈ items.map Prod.fst, ReadCandidate effect complete)
    (guards : ∀ effect ∈ items.map Prod.fst, GuardTrue ctx effect complete)
    (agrees : AgreesOnTypes types sourceEnv complete)
    (encoded : GenericStateEncoding.encodeState state current = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length < Field.modulus) (modulus : ctx.modulus = Field.modulus) :
    ∃ finalEnv finalState finalSlots finalReads,
      SourceEffects.fold ctx (items.map Prod.fst) (sourceEnv, current) = .ok (finalEnv, finalState) ∧
      GenericStateEncoding.encodeState state finalState = some finalSlots ∧
      final = ⟨[.vector finalSlots], finalReads⟩ ∧
      AgreesOnTypes finalTypes finalEnv complete := by
  induction compiled generalizing types finalTypes sourceEnv current slots reads segments final with
  | nil before =>
    cases validated
    cases availability
    change Except.ok [] = Except.ok segments at evaluated
    cases evaluated
    cases trace
    exact ⟨sourceEnv, current, slots, reads, rfl, encoded, rfl, agrees⟩
  | @cons item rest before next plan offsets chunk chunks step operations tail ih =>
    obtain ⟨readAvailable, writeAvailable, tailAvailable⟩ := availability
    obtain ⟨nextTypes, validatedHead, validatedTail⟩ := ValidatedEffects.uncons validated
    simp only [List.mapM_cons, bind_ok] at evaluated
    obtain ⟨head, headEvaluation, remaining, tailEvaluation, joined⟩ := evaluated
    cases joined
    cases trace with
    | cons _ _ _ middle _ firstRun restRun =>
      have compiledHead : Impact.appendEffectWithActivity state item.1 none before = .ok next := by
        simpa using step
      have exactSuffix : (next.operations.drop before.operations.length).mapM
          (GenericStateOps.evalOp ctx complete) = .ok head := by
        rw [operations, List.drop_left]
        exact headEvaluation
      obtain ⟨nextEnv, nextState, nextSlots, nextReads, firstStep, nextEncoded, middleShape, nextAgrees⟩ :=
        checked_effect_step ctx state types nextTypes item.1 sourceEnv complete current slots reads
          before next head middle validatedHead (operands item.1 (by simp)) agrees
          (candidates item.1 (by simp)) readAvailable writeAvailable
          (guards item.1 (by simp)) compiledHead exactSuffix
          firstRun encoded distinct stateBound modulus
      subst middle
      obtain ⟨finalEnv, finalState, finalSlots, finalReads, restFold, finalEncoded, finalShape, finalAgrees⟩ :=
        ih nextTypes finalTypes nextEnv nextState nextSlots nextReads remaining final validatedTail
          (tailAvailable _ _ firstStep compiledHead)
          tailEvaluation restRun (fun effect member => operands effect (by simp [member]))
          (fun effect member => candidates effect (by simp [member]))
          (fun effect member => guards effect (by simp [member])) nextAgrees nextEncoded
      refine ⟨finalEnv, finalState, finalSlots, finalReads, ?_, finalEncoded, finalShape, finalAgrees⟩
      rw [List.map_cons, SourceEffects.fold_cons, firstStep]
      exact restFold

private theorem scalar_read_scope {effects : List Effect} (admitted : ScalarStateEffects effects) :
    ScalarReadEffects effects := by
  induction admitted with
  | nil => intro effect member; exact False.elim (List.not_mem_nil member)
  | @cons effect rest head tail ih =>
    intro found member
    rcases List.mem_cons.mp member with rfl | inTail
    · cases head <;> constructor
    · exact ih found inTail

private theorem validated_types_complete {state : List StateDecl}
    {initial final : TypeEnv} {effects : List Effect} {complete : EvalEnv}
    (validated : ValidatedEffects state initial effects final)
    (initialComplete : ∀ name ty, initial.lookup name = some ty →
      ∃ raw value, complete.lookup name = some raw ∧ raw.as ty = some value)
    (candidates : ∀ effect ∈ effects, ReadCandidate effect complete) :
    ∀ name ty, final.lookup name = some ty →
      ∃ raw value, complete.lookup name = some raw ∧ raw.as ty = some value := by
  induction validated with
  | nil => exact initialComplete
  | @readCell env final rest stateName destination ty declared fresh tail ih =>
    have candidate := candidates (.readCell stateName destination ty) (by simp)
    obtain ⟨value, found, canonical⟩ := candidate
    have nextComplete : ∀ name foundTy, (env ++ [(destination, ty)]).lookup name = some foundTy →
        ∃ raw value, complete.lookup name = some raw ∧ raw.as foundTy = some value := by
      intro name foundTy typed
      by_cases same : name = destination
      · subst name
        simp [List.lookup_append, fresh] at typed
        subst foundTy
        exact ⟨Value.pack ty value, value, found, number_pack_as ty value canonical⟩
      · have unequal : (name == destination) = false := by simp [same]
        simp only [List.lookup_append, List.lookup_cons, unequal,
          List.lookup_nil, Option.or_none] at typed
        exact initialComplete name foundTy typed
    apply ih nextComplete
    intro effect member
    exact candidates effect (by simp [member])
  | @readMap env final rest stateName destination keyTy valueTy key declared keyValid fresh tail ih =>
    have candidate := candidates (.readMap stateName destination keyTy valueTy key) (by simp)
    obtain ⟨value, found, canonical⟩ := candidate
    have nextComplete : ∀ name foundTy, (env ++ [(destination, valueTy)]).lookup name = some foundTy →
        ∃ raw value, complete.lookup name = some raw ∧ raw.as foundTy = some value := by
      intro name foundTy typed
      by_cases same : name = destination
      · subst name
        simp [List.lookup_append, fresh] at typed
        subst foundTy
        exact ⟨Value.pack valueTy value, value, found, number_pack_as valueTy value canonical⟩
      · have unequal : (name == destination) = false := by simp [same]
        simp only [List.lookup_append, List.lookup_cons, unequal,
          List.lookup_nil, Option.or_none] at typed
        exact initialComplete name foundTy typed
    apply ih nextComplete
    intro effect member
    exact candidates effect (by simp [member])
  | @require env final rest condition conditionValid tail ih =>
    apply ih initialComplete
    intro effect member
    exact candidates effect (by simp [member])
  | @writeCell env final rest stateName ty value declared valueValid tail ih =>
    apply ih initialComplete
    intro effect member
    exact candidates effect (by simp [member])
  | @writeMap env final rest stateName keyTy valueTy key value declared keyValid valueValid tail ih =>
    apply ih initialComplete
    intro effect member
    exact candidates effect (by simp [member])
  | @requireAbsent env final rest stateName keyTy valueTy key declared keyValid tail ih =>
    apply ih initialComplete
    intro effect member
    exact candidates effect (by simp [member])

theorem unguarded_read_scope (entry : Entrypoint) (unguarded : entry.effectGuards.all Option.isNone = true)
    (admitted : ScalarStateEffects entry.effects) :
    GuardedScalarReadEffects entry.effectGuards entry.effects.zipIdx := by
  intro item member
  rw [GuardedEffectEvaluation.all_none_guard_at entry.effectGuards unguarded item.2]
  apply GuardedScalarReadEffect.unguarded
  apply scalar_read_scope admitted item.1
  have projected : item.1 ∈ entry.effects.zipIdx.map Prod.fst := List.mem_map_of_mem member
  simpa only [List.zipIdx_map_fst] using projected

/-- An accepted unguarded entrypoint with a typed initial state and decoded
candidate bindings agrees with checked native execution of its full effect
sequence, including the actual public-input prefix and the emitted assertion
checks. The result exposes the final typed environment for return checking. -/
theorem lower_checked_effects (ctx : EvalContext) (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (base decoded : EvalEnv) (witness : Assignment)
    (initial : LedgerState) (slots : List NativeState.Slot)
    (native : List NativeState.Op) (final : NativeState.Machine)
    (lowered : Impact.lower state entry = .ok plan)
    (unguarded : entry.effectGuards.all Option.isNone = true) (admitted : ScalarStateEffects entry.effects)
    (operands : ∀ effect ∈ entry.effects, ScalarOperands effect)
    (publicCompatible : ∀ input ∈ entry.circuit.inputs, Impact.publicInputScalarCompatible input)
    (decodedReads : decodeReads (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs))
      witness = .ok decoded)
    (distinctReads : (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)).Pairwise
      (fun left right => left.name ≠ right.name))
    (readFacts : ∀ effect ∈ entry.effects, match effect with
      | .readCell _ destination ty | .readMap _ destination _ ty _ =>
        base.lookup destination = none ∧
        ty.validate {poseidon2 := true, stateCells := true, stateMaps := true} = .ok () ∧
        (witness ("%input_" ++ destination)).val ≤ Native.sourceMaximum ty
      | _ => True)
    (noPagedMapWrites : MapWriteItemsDisjoint entry.pagedBindings entry.effects.zipIdx)
    (availability : ∀ inputPlan, inputPlan.pagedBindings = entry.pagedBindings →
      EffectAvailability {ctx with pagedBindings := entry.pagedBindings} state
        (base, initial) inputPlan entry.effects.zipIdx)
    (guardValues : ∀ guard ∈ plan.guards,
      guard.eval {ctx with pagedBindings := entry.pagedBindings} (base ++ decoded) = .ok true)
    (initialAgreement : AgreesOnTypes (initialEffectTypeEnv entry) base (base ++ decoded))
    (encoded : GenericStateEncoding.encodeState state initial = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length < Field.modulus) (modulus : ctx.modulus = Field.modulus)
    (evaluated : GenericStateOps.evalPlan
      {ctx with pagedBindings := entry.pagedBindings} (base ++ decoded) plan = .ok native)
    (checked : NativeState.run native ⟨[.vector slots], []⟩ = some final) :
    ∃ finalTypes finalEnv finalState finalSlots finalReads,
      ValidatedEffects state (initialEffectTypeEnv entry) entry.effects finalTypes ∧
      runEffectsWithGuardsAndEnv {ctx with pagedBindings := entry.pagedBindings}
        entry.effects entry.effectGuards base initial =
        .ok (finalEnv, finalState) ∧
      GenericStateEncoding.encodeState state finalState = some finalSlots ∧
      final = ⟨[.vector finalSlots], finalReads⟩ ∧
      AgreesOnTypes finalTypes finalEnv (base ++ decoded) ∧
      ((∀ name ty, (initialEffectTypeEnv entry).lookup name = some ty →
          ∃ raw value, (base ++ decoded).lookup name = some raw ∧ raw.as ty = some value) →
        ∀ name ty, finalTypes.lookup name = some ty →
          ∃ raw value, (base ++ decoded).lookup name = some raw ∧ raw.as ty = some value) := by
  have scope := unguarded_read_scope entry unguarded admitted
  let effectCtx := {ctx with pagedBindings := entry.pagedBindings}
  obtain ⟨finalTypes, validated⟩ := lower_validated_effects state entry plan lowered admitted
  obtain ⟨offsets, inputPlan, chunks, publicNative, segments, _, publicAccepted,
    chunkTrace, _, publicEvaluated, effectEvaluated, sequence⟩ :=
    GuardedPlanActivity.lower_scoped_guarded_evaluation state entry plan effectCtx (base ++ decoded)
      native lowered scope evaluated
  obtain ⟨publicReads, _, publicRun⟩ := GenericStateAdmissionPrefix.public_prefix_run_from
    entry.circuit.inputs {pagedBindings := entry.pagedBindings} inputPlan rfl
    effectCtx (base ++ decoded) publicNative [.vector slots] [] publicAccepted
    publicCompatible publicEvaluated
  rw [sequence, NativeState.run_append, publicRun, Option.bind_some] at checked
  have nativeTrace := (GenericStateVM.run_chunks_iff segments _ final).mp checked
  have orderedEffects := List.zipIdx_map_fst 0 entry.effects
  have typedTrace : ValidatedEffects state (initialEffectTypeEnv entry)
      (entry.effects.zipIdx.map Prod.fst) finalTypes := by rwa [orderedEffects]
  have compiled : GuardedEffectEvaluation.GuardedEffectOperationChunks state [] entry.effects.zipIdx
      inputPlan plan offsets chunks :=
    GuardedEffectEvaluation.unguarded_chunks_of_all_none unguarded chunkTrace
  have inputBindings : inputPlan.pagedBindings = entry.pagedBindings :=
    Impact.publicInputPlan_pagedBindings entry.circuit.inputs
      {pagedBindings := entry.pagedBindings} inputPlan publicAccepted
  have candidates : ∀ effect ∈ entry.effects, ReadCandidate effect (base ++ decoded) := by
    intro effect present
    have facts := readFacts effect present
    cases effect <;> try trivial
    case readCell name destination ty =>
      obtain ⟨value, lookup, canonical, _⟩ := GenericStateReadCandidates.readCell_candidate
        state entry plan base decoded witness name destination ty lowered scope present decodedReads
        distinctReads facts.1 facts.2.1 facts.2.2
      exact ⟨value, lookup, canonical⟩
    case readMap name destination keyTy valueTy key =>
      obtain ⟨value, lookup, canonical, _⟩ := GenericStateReadCandidates.readMap_candidate
        state entry plan base decoded witness name destination keyTy valueTy key lowered scope present
        decodedReads distinctReads facts.1 facts.2.1 facts.2.2
      exact ⟨value, lookup, canonical⟩
  have assertions : ∀ effect ∈ entry.effects, GuardTrue effectCtx effect (base ++ decoded) := by
    intro effect present
    cases effect <;> try trivial
    case require condition =>
      have projected : Effect.require condition ∈ entry.effects.zipIdx.map Prod.fst := by
        simpa only [orderedEffects] using present
      obtain ⟨⟨effect, index⟩, occurrence, same⟩ := List.mem_map.mp projected
      change effect = Effect.require condition at same
      subst effect
      exact guardValues condition (GuardedPlanAssertions.lower_unguarded_require_assertion
        state entry plan condition index lowered scope noPagedMapWrites occurrence
        (GuardedEffectEvaluation.all_none_guard_at entry.effectGuards unguarded index))
  have scopedAvailability : EffectAvailability effectCtx state
      (base, initial) inputPlan entry.effects.zipIdx := by
    simpa [effectCtx] using availability inputPlan inputBindings
  obtain ⟨finalEnv, finalState, finalSlots, finalReads, folded, finalEncoded, layout, agreement⟩ :=
    checked_effects_fold effectCtx state entry.effects.zipIdx (initialEffectTypeEnv entry) finalTypes
      base (base ++ decoded) initial slots publicReads inputPlan plan offsets chunks segments final
      typedTrace scopedAvailability
      compiled effectEvaluated nativeTrace (by rwa [orderedEffects])
      (by rwa [orderedEffects]) (by rwa [orderedEffects]) initialAgreement encoded distinct
      stateBound modulus
  refine ⟨finalTypes, finalEnv, finalState, finalSlots, finalReads, validated, ?_, finalEncoded,
    layout, agreement, ?_⟩
  have guardLength := lower_guard_metadata_valid state entry plan lowered
  have allNone : ∀ item ∈ entry.effects.zipIdx,
      entry.effectGuards[item.2]?.getD none = none := by
    intro item member
    exact GuardedEffectEvaluation.all_none_guard_at entry.effectGuards unguarded item.2
  have pageTargetsSafe : GuardedSourceEffects.GuardedPageWritePreflightTargetSafe
      effectCtx entry.effectGuards entry.effects.zipIdx := by
    intro item member selected
    rw [allNone item member] at selected
    simp at selected
  have pagePreflight := GuardedSourceEffects.guardedPageWritePreflight_ok_of_targetSafe
    effectCtx entry.effectGuards entry.effects.zipIdx pageTargetsSafe
  have sourceRun := GuardedSourceEffects.runEffectsWithGuardsAndEnv_eq_fold
    effectCtx entry.effects entry.effectGuards (base, initial)
    (by simpa using guardLength) scope pagePreflight
  rw [sourceRun, guarded_fold_eq_sourceFold_all_none effectCtx entry.effectGuards
    entry.effects.zipIdx (base, initial) allNone]
  simpa only [List.zipIdx_map_fst] using folded
  intro initialComplete
  exact validated_types_complete validated initialComplete candidates

end Noctium.Verification.GenericStateEffectFold
