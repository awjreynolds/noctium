import Noctium.Verification.GenericStateEffectFold
import Noctium.Verification.GuardedMapReadAuthentication
import Noctium.Verification.GuardedRequireSemantics
import Noctium.Verification.GuardedWriteSourceStep
import Noctium.Verification.GuardedWriteEffectStep
import Noctium.Verification.GuardedCellEffectStep
import Noctium.Verification.GuardedSourceEffects
import Noctium.Verification.GuardedPlanExecution
import Noctium.Verification.GuardedPlanTrace

namespace Noctium.Verification.GuardedStateEffectFold
open Backend NativeRelation NativeState ScalarNormalization
open GenericStateCheckedReadTrace GenericStateEffectStep GenericStateEffectValidation
open GenericStateInputValues GenericStatePrefixEnvironment
open GuardedEffectEvaluation

private def entryEffectContext (ctx : EvalContext) (entry : Entrypoint) : EvalContext :=
  {({ctx with pagedBindings := entry.pagedBindings}) with
    pagedBindingsV2 := entry.pagedBindingsV2}

/-- The unguarded case needs both source-side availability checks. A guarded
Cell read needs the read check only when its guard selects the native read.
Guarded writes also need their exact target exclusions, since their source
runner rejects writes to protected paged fields. -/
def GuardedWriteTargetAvailable (ctx : EvalContext) (before : Impact.Plan) :
    Effect → Prop
  | .writeCell name _ _ =>
      (∀ binding ∈ ctx.pagedBindings,
        name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages) ∧
      (∀ binding ∈ ctx.pagedBindingsV2, binding.names.contains name = false)
  | .writeMap name _ _ _ _ =>
      before.pagedBindings = ctx.pagedBindings ∧
        (∀ binding ∈ ctx.pagedBindings,
          name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages) ∧
        (∀ binding ∈ ctx.pagedBindingsV2, binding.names.contains name = false)
  | _ => True

def GuardedEffectStepAvailability (ctx : EvalContext) (frame : SourceEffects.Frame)
    (before : Impact.Plan) (guard : Option (Expr .bool)) (effect : Effect) : Prop :=
  match guard with
  | none =>
      SourceReadAvailable ctx frame.2 effect ∧
      SourceWriteAvailable ctx frame.2 before effect
  | some condition =>
      (∀ active, condition.eval ctx frame.1 = .ok active → active = true →
        SourceReadAvailable ctx frame.2 effect) ∧
      GuardedWriteTargetAvailable ctx before effect

/-- Availability follows each successful source transition and corresponding
compiler append, so later reads and writes are checked against their actual
ledger state and plan prefix. -/
def EffectAvailability (ctx : EvalContext) (state : List StateDecl)
    (entry : Entrypoint) (frame : SourceEffects.Frame) (before : Impact.Plan) :
    List (Effect × Nat) → Prop
  | [] => True
  | item :: rest =>
      let guard := entry.effectGuardAt item.2
      GuardedEffectStepAvailability ctx frame before guard item.1 ∧
      ∀ nextFrame nextPlan,
        GuardedSourceEffects.step ctx guard item.1 frame = .ok nextFrame →
        Impact.appendEffectWithActivity state item.1 guard before = .ok nextPlan →
        EffectAvailability ctx state entry nextFrame nextPlan rest

private theorem bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem guarded_step_success_page_write_target_safe (ctx : EvalContext)
    (guard : Option (Expr .bool)) (effect : Effect) (frame : SourceEffects.Frame)
    (next : SourceEffects.Frame)
    (supported : GuardedScalarReadEffect guard effect)
    (success : GuardedSourceEffects.step ctx guard effect frame = .ok next) :
    guard.isSome → GuardedSourceEffects.PagedPageWriteTargetSafe ctx effect := by
  cases guard with
  | none => simp
  | some condition =>
    intro _
    cases supported with
    | require _ _ => simp [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget]
    | readCell _ _ _ _ =>
      simp [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget]
    | readMap _ _ _ _ _ _ =>
      simp [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget]
    | writeCell _ name ty value =>
      have pagesSafe : ctx.pagedBindings.any
          (fun binding => binding.pages == name) = false := by
        cases pages : ctx.pagedBindings.any (fun binding => binding.pages == name) with
        | false => rfl
        | true =>
          obtain ⟨binding, member, pageMatch⟩ := List.any_eq_true.mp pages
          have pageBound : ∃ binding ∈ ctx.pagedBindings, binding.pages = name :=
            ⟨binding, member, beq_iff_eq.mp pageMatch⟩
          have failed : GuardedSourceEffects.step ctx (some condition)
              (.writeCell name ty value) frame =
              .error "guarded paged OpaqueBytes Map writes unsupported" := by
            change runEffectsWithGuardsAndEnv ctx [.writeCell name ty value]
              [some condition] frame.1 frame.2 =
              .error "guarded paged OpaqueBytes Map writes unsupported"
            simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, pageBound] <;> rfl
          rw [failed] at success
          simp at success
      simpa [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget]
        using pagesSafe
    | writeMap _ name keyTy valueTy key value =>
      have pagesSafe : ctx.pagedBindings.any
          (fun binding => binding.pages == name) = false := by
        cases pages : ctx.pagedBindings.any (fun binding => binding.pages == name) with
        | false => rfl
        | true =>
          obtain ⟨binding, member, pageMatch⟩ := List.any_eq_true.mp pages
          have pageBound : ∃ binding ∈ ctx.pagedBindings, binding.pages = name :=
            ⟨binding, member, beq_iff_eq.mp pageMatch⟩
          have failed : GuardedSourceEffects.step ctx (some condition)
              (.writeMap name keyTy valueTy key value) frame =
              .error "guarded paged OpaqueBytes Map writes unsupported" := by
            change runEffectsWithGuardsAndEnv ctx
              [.writeMap name keyTy valueTy key value] [some condition]
              frame.1 frame.2 =
              .error "guarded paged OpaqueBytes Map writes unsupported"
            simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, pageBound] <;> rfl
          rw [failed] at success
          simp at success
      simpa [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget]
        using pagesSafe

private theorem guarded_fold_success_page_write_target_safe (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (items : List (Effect × Nat))
    (frame : SourceEffects.Frame) (final : SourceEffects.Frame)
    (scope : GuardedScalarReadEffects guards items)
    (success : GuardedSourceEffects.fold ctx guards items frame = .ok final) :
    GuardedSourceEffects.GuardedPageWritePreflightTargetSafe ctx guards items := by
  induction items generalizing frame final with
  | nil =>
    intro item member
    simp at member
  | cons item rest ih =>
    rw [GuardedSourceEffects.fold_cons] at success
    obtain ⟨middle, headSuccess, tailSuccess⟩ := (bind_ok.mp success)
    have headScope := scope item (by simp)
    have headSafe := guarded_step_success_page_write_target_safe ctx
      (guards[item.2]?.getD none) item.1 frame middle headScope headSuccess
    have tailScope : GuardedScalarReadEffects guards rest := by
      intro next member
      exact scope next (by simp [member])
    have tailSafe := ih _ _ tailScope tailSuccess
    intro next member guardActive
    rcases List.mem_cons.mp member with equal | member
    · cases equal
      exact headSafe guardActive
    · exact tailSafe next member guardActive

private theorem assertion_prefix {state : List StateDecl} {guards : List (Option (Expr .bool))}
    {items : List (Effect × Nat)} {before plan : Impact.Plan} {offsets : List Nat}
    {chunks : List (List Impact.Op)}
    (compiled : GuardedEffectOperationChunks state guards items before plan offsets chunks)
    (scope : GuardedScalarReadEffects guards items)
    (noPagedMapWrites : MapWriteItemsDisjoint before.pagedBindings items) :
    ∀ expression ∈ before.guards, expression ∈ plan.guards := by
  induction compiled with
  | nil _ => exact fun _ member => member
  | @cons item rest before next plan offsets chunk chunks step _ _ ih =>
    intro expression member
    have headScope := scope item (by simp)
    have tailScope : GuardedScalarReadEffects guards rest := by
      intro found present
      exact scope found (by simp [present])
    have headNoPaged : MapWriteTargetDisjoint before.pagedBindings item.1 := by
      apply noPagedMapWrites item.1
      simp
    have nextBindings := GuardedEffectPrefix.appendEffectWithActivity_pagedBindings
      state item.1 (guards[item.2]?.getD none) before next
      (guardedScalarReadEffect_prefixScope headScope)
      (by simpa [GuardedEffectPrefix.ReadTraceNoPagedMapWrite,
        MapWriteTargetDisjoint] using headNoPaged) step
    have tailNoPaged : MapWriteItemsDisjoint next.pagedBindings rest := by
      intro found present
      change MapWriteTargetDisjoint next.pagedBindings found
      rw [nextBindings]
      apply noPagedMapWrites found
      simp [present]
    apply ih tailScope tailNoPaged
    have appended := GuardedPlanAssertions.appendEffectWithActivity_guarded_assertion_chunk
      state item.1 (guards[item.2]?.getD none) headScope before next headNoPaged step
    rw [appended]
    exact List.mem_append_left _ member

/-- Inactive public reads bind the typed scalar default in the complete candidate
environment. A successful active read authenticates its value against the VM. -/
def InactiveReadCandidate (effect : Effect) (complete : EvalEnv) : Prop :=
  match effect with
  | .readCell _ destination ty | .readMap _ destination _ ty _ =>
    ∃ support : ScalarType ty,
      complete.lookup destination = some (Value.pack ty (sourceValue support zero))
  | _ => True

private theorem candidate_is_default {ty : Ty} {candidate : ty.Denote}
    (canonical : Canonical ty candidate) (asZero : sourceScalar? ty candidate = some zero) :
    ∃ support : ScalarType ty, candidate = sourceValue support zero := by
  obtain ⟨support⟩ := GenericStateWriteEvaluation.scalarType_of_canonical canonical
  refine ⟨support, ?_⟩
  have fieldZero := Option.some.inj ((sourceScalar_number support candidate).symm.trans asZero)
  have noWrap := scalar_no_wrap _ (scalar_number_canonical support candidate canonical)
  have numberZero : number support candidate = 0 :=
    noWrap.symm.trans (congrArg Fin.val fieldZero)
  cases support with
  | native => exact numberZero
  | uint => exact numberZero
  | bool => cases candidate <;> simp_all [ScalarNormalization.number, sourceValue, zero]

private theorem checked_guarded_readMap (ctx : EvalContext) (state : List StateDecl)
    (types : TypeEnv) (name destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (guard : Expr .bool) (sourceEnv complete : EvalEnv) (current : LedgerState)
    (slots : List NativeState.Slot) (reads : List NativeState.Cell)
    (before plan : Impact.Plan) (segment : List NativeState.Op) (after : NativeState.Machine)
    (declared : HasDeclaration state name (.map keyTy valueTy))
    (fresh : types.lookup destination = none)
    (keyValid : key.validate stateEffectCaps types = .ok ())
    (operand : ScalarExpression key) (agrees : AgreesOnTypes types sourceEnv complete)
    (candidate : ReadCandidate (.readMap name destination keyTy valueTy key) complete)
    (active : Bool) (sourceGuard : guard.eval ctx sourceEnv = .ok active)
    (sameGuard : guard.eval ctx sourceEnv = guard.eval ctx complete)
    (inactive : active = false →
      InactiveReadCandidate (.readMap name destination keyTy valueTy key) complete)
    (compiled : Impact.appendEffectWithActivity state (.readMap name destination keyTy valueTy key)
      (some guard) before = .ok plan)
    (evaluated : (if active then (plan.operations.drop before.operations.length).mapM
        (GenericStateOps.evalOp ctx complete) else .ok []) = .ok segment)
    (checked : NativeState.run segment ⟨[.vector slots], reads⟩ = some after)
    (encoded : GenericStateEncoding.encodeState state current = some slots)
    (modulus : ctx.modulus = Field.modulus) :
    ∃ nextEnv nextReads,
      runEffectsWithGuardsAndEnv ctx [.readMap name destination keyTy valueTy key] [some guard]
        sourceEnv current = .ok (nextEnv, current) ∧
      after = ⟨[.vector slots], nextReads⟩ ∧
      AgreesOnTypes (types ++ [(destination, valueTy)]) nextEnv complete := by
  cases active with
  | false =>
    obtain ⟨support, lookup⟩ := inactive rfl
    have empty : segment = [] := (Except.ok.inj (show Except.ok [] = .ok segment from evaluated)).symm
    subst segment
    exact ⟨_, reads,
      GuardedScalarInput.run_inactive_scalarMap_read ctx sourceEnv current name destination
        key support guard sourceGuard,
      (Option.some.inj checked).symm,
      extend_read types sourceEnv complete destination valueTy _ agrees fresh lookup⟩
  | true =>
    obtain ⟨value, lookup, canonical⟩ := candidate
    obtain ⟨declaration, found, kind⟩ := declared
    obtain ⟨sourceStep, machine⟩ :=
      GuardedMapReadAuthentication.active_readMap_candidate_source_step ctx sourceEnv complete
        state current slots name destination keyTy valueTy key operand
        (eval_scoped types sourceEnv complete agrees ctx stateEffectCaps key keyValid)
        guard sourceGuard sameGuard value before plan segment reads after compiled
        declaration found kind encoded lookup canonical modulus (by simpa using evaluated) checked
    exact ⟨_, _, sourceStep, machine,
      extend_read types sourceEnv complete destination valueTy _ agrees fresh lookup⟩

private theorem checked_guarded_require (ctx : EvalContext) (state : List StateDecl)
    (types : TypeEnv) (guard required : Expr .bool) (sourceEnv complete : EvalEnv)
    (current : LedgerState) (slots : List NativeState.Slot) (reads : List NativeState.Cell)
    (before plan : Impact.Plan) (segment : List NativeState.Op) (after : NativeState.Machine)
    (requiredValid : required.validate stateEffectCaps types = .ok ())
    (operand : ScalarExpression required) (agrees : AgreesOnTypes types sourceEnv complete)
    (active : Bool) (sourceGuard : guard.eval ctx sourceEnv = .ok active)
    (completeGuard : guard.eval ctx complete = .ok active)
    (assertion : (Impact.totalizeActivityCondition guard required).eval ctx complete = .ok true)
    (compiled : Impact.appendEffectWithActivity state (.require required)
      (some guard) before = .ok plan)
    (evaluated : (if active then (plan.operations.drop before.operations.length).mapM
        (GenericStateOps.evalOp ctx complete) else .ok []) = .ok segment)
    (checked : NativeState.run segment ⟨[.vector slots], reads⟩ = some after)
    (modulus : ctx.modulus = Field.modulus) :
    runEffectsWithGuardsAndEnv ctx [.require required] [some guard] sourceEnv current =
      .ok (sourceEnv, current) ∧ after = ⟨[.vector slots], reads⟩ := by
  have shape := GuardedRequireSemantics.appendEffectWithActivity_require_shape
    state guard required before plan compiled
  have empty : segment = [] := by
    have evalNil : (Except.ok [] : Except String (List NativeState.Op)) = .ok segment := by
      cases active <;> simpa [shape, List.drop_length, Pure.pure, Except.pure] using evaluated
    exact (Except.ok.inj evalNil).symm
  subst segment
  refine ⟨?_, (Option.some.inj checked).symm⟩
  rw [GuardedRequireSemantics.run_guarded_require ctx sourceEnv current guard required active sourceGuard]
  cases active with
  | false => rfl
  | true =>
    have completeRequired : required.eval ctx complete = .ok true :=
      (GuardedRequireSemantics.totalizeActivityCondition_active_eval ctx complete guard required
        operand modulus completeGuard).symm.trans assertion
    have sourceRequired := (eval_scoped types sourceEnv complete agrees ctx stateEffectCaps
      required requiredValid).trans completeRequired
    exact GenericStateVM.require_source_step ctx sourceEnv current required sourceRequired

private theorem unguarded_singleton (ctx : EvalContext) (effect : Effect)
    (env : EvalEnv) (state : LedgerState) :
    runEffectsWithGuardsAndEnv ctx [effect] [none] env state =
      SourceEffects.step ctx effect (env, state) := by
  change runEffectsWithEnv ctx [effect] env state = _
  rw [SourceEffects.runEffectsWithEnv_eq_fold, SourceEffects.fold_cons]
  cases SourceEffects.step ctx effect (env, state) <;> rfl

private theorem guard_some_eval (ctx : EvalContext) (env : EvalEnv) (guard : Expr .bool)
    (activity : Option Bool)
    (evaluated : (some guard).mapM (Expr.eval ctx env) = .ok activity) :
    ∃ active, activity = some active ∧ guard.eval ctx env = .ok active := by
  cases result : guard.eval ctx env with
  | error message => simp [Option.mapM, result, Except.map, Functor.map] at evaluated
  | ok active =>
    have same : some active = activity := by
      simpa [Option.mapM, result, Except.map, Functor.map] using evaluated
    exact ⟨active, same.symm, rfl⟩

private theorem checked_step (ctx : EvalContext) (state : List StateDecl)
    (types nextTypes : TypeEnv) (effect : Effect) (guard : Option (Expr .bool))
    (sourceEnv complete : EvalEnv) (current : LedgerState)
    (slots : List NativeState.Slot) (reads : List NativeState.Cell)
    (before plan : Impact.Plan) (segment : List NativeState.Op) (after : NativeState.Machine)
    (validated : EffectValidation state types effect nextTypes)
    (scope : GuardedScalarReadEffect guard effect)
    (operands : ScalarOperands effect) (agrees : AgreesOnTypes types sourceEnv complete)
    (candidate : ReadCandidate effect complete)
    (availability : GuardedEffectStepAvailability ctx (sourceEnv, current) before guard effect)
    (guardValid : ∀ condition, guard = some condition →
      condition.validate stateEffectCaps types = .ok ())
    (inactiveCandidate : ∀ condition, guard = some condition →
      condition.eval ctx complete = .ok false → InactiveReadCandidate effect complete)
    (assertions : ∀ condition ∈ GuardedPlanAssertions.guardedEffectAssertionChunk
      guard effect before.reads.length, condition.eval ctx complete = .ok true)
    (compiled : Impact.appendEffectWithActivity state effect guard before = .ok plan)
    (activity : Option Bool) (activation : guard.mapM (Expr.eval ctx complete) = .ok activity)
    (evaluated : (if activity.getD true then
        (plan.operations.drop before.operations.length).mapM
          (GenericStateOps.evalOp ctx complete) else .ok []) = .ok segment)
    (checked : NativeState.run segment ⟨[.vector slots], reads⟩ = some after)
    (encoded : GenericStateEncoding.encodeState state current = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length < Field.modulus) (modulus : ctx.modulus = Field.modulus) :
    ∃ nextEnv nextState nextSlots nextReads,
      runEffectsWithGuardsAndEnv ctx [effect] [guard] sourceEnv current = .ok (nextEnv, nextState) ∧
      GenericStateEncoding.encodeState state nextState = some nextSlots ∧
      after = ⟨[.vector nextSlots], nextReads⟩ ∧
      AgreesOnTypes nextTypes nextEnv complete := by
  cases guard with
  | none =>
    obtain ⟨readAvailable, writeAvailable⟩ := availability
    have noneActivity : activity = none := (Except.ok.inj
      (show (Except.ok none : Except String (Option Bool)) = .ok activity from activation)).symm
    subst activity
    have guardHolds : GuardTrue ctx effect complete := by
      cases effect <;> try exact True.intro
      case require condition =>
        apply assertions
        change condition ∈ [condition]
        simp
    rw [unguarded_singleton]
    exact checked_effect_step ctx state types nextTypes effect sourceEnv complete current
      slots reads before plan segment after validated operands agrees candidate
      readAvailable writeAvailable guardHolds
      compiled evaluated checked encoded distinct stateBound modulus
  | some condition =>
    rcases availability with ⟨readAvailableForActive, writeAvailable⟩
    obtain ⟨active, activityShape, completeGuard⟩ := guard_some_eval ctx complete condition
      activity activation
    subst activity
    have valid := guardValid condition rfl
    have sameGuard := eval_scoped types sourceEnv complete agrees ctx stateEffectCaps condition valid
    have sourceGuard := sameGuard.trans completeGuard
    have skipped : active = false → segment = [] := by
      intro inactive
      rw [inactive] at evaluated
      exact (Except.ok.inj (show Except.ok [] = .ok segment from evaluated)).symm
    have emptyRun : active = false → after = ⟨[.vector slots], reads⟩ := by
      intro inactive
      rw [skipped inactive] at checked
      exact (Option.some.inj checked).symm
    have suffix : active = true →
        (plan.operations.drop before.operations.length).mapM
          (GenericStateOps.evalOp ctx complete) = .ok segment := by
      intro enabled
      simpa [enabled] using evaluated
    cases scope with
    | readCell _ name destination ty =>
      have readAvailable : active = true →
          ¬ (name ∈ current.pagedPublished ∧
            ((∃ binding, binding ∈ ctx.pagedBindings ∧ binding.root = name) ∨
             (∃ binding, binding ∈ ctx.pagedBindingsV2 ∧ binding.root = name))) := by
        intro activeTrue
        have sourceGuardEval : condition.eval ctx sourceEnv = .ok active :=
          sameGuard.trans completeGuard
        have available := readAvailableForActive active sourceGuardEval activeTrue
        simpa [SourceReadAvailable] using available
      obtain ⟨nextEnv, nextState, nextSlots, nextReads, source, encoding, machine, agreement, _⟩ :=
        GuardedCellEffectStep.checked_guarded_readCell ctx state types nextTypes sourceEnv complete
          current slots reads name destination ty condition active validated agrees candidate
          valid completeGuard
          (fun inactive => inactiveCandidate condition rfl (by simpa [inactive] using completeGuard))
          before plan segment after compiled suffix skipped checked encoded readAvailable modulus
      exact ⟨nextEnv, nextState, nextSlots, nextReads, source, encoding, machine, agreement⟩
    | require _ required =>
      cases validated with
      | require requiredValid =>
        have assertion := assertions (Impact.totalizeActivityCondition condition required) (by
          simp [GuardedPlanAssertions.guardedEffectAssertionChunk])
        obtain ⟨source, machine⟩ := checked_guarded_require ctx state types condition required
          sourceEnv complete current slots reads before plan segment after requiredValid operands agrees
          active sourceGuard completeGuard assertion compiled evaluated checked modulus
        exact ⟨sourceEnv, current, slots, reads, source, encoded, machine, agrees⟩
    | readMap _ name destination keyTy valueTy key =>
      cases validated with
      | readMap declared keyValid fresh =>
        obtain ⟨nextEnv, nextReads, source, machine, agreement⟩ :=
          checked_guarded_readMap ctx state types name destination keyTy valueTy key condition
            sourceEnv complete current slots reads before plan segment after declared fresh
            keyValid operands agrees candidate active sourceGuard sameGuard
            (fun inactive => inactiveCandidate condition rfl (by simpa [inactive] using completeGuard))
            compiled evaluated checked encoded modulus
        exact ⟨nextEnv, current, slots, nextReads, source, encoded, machine, agreement⟩
    | writeCell _ name ty expression =>
      have notPagedMap : ctx.pagedBindings.any
          (fun binding => binding.pages == name) = false := by
        cases pages : ctx.pagedBindings.any (fun binding => binding.pages == name) with
        | false => rfl
        | true =>
          obtain ⟨binding, member, pageMatch⟩ := List.any_eq_true.mp pages
          exact False.elim
            ((writeAvailable.1 binding member).2.2 (beq_iff_eq.mp pageMatch).symm)
      cases enabled : active with
      | false =>
        cases validated
        exact ⟨sourceEnv, current, slots, reads,
          GuardedWriteSourceStep.run_inactive_writeCell ctx sourceEnv current name expression
            notPagedMap condition (by simpa [enabled] using sourceGuard),
          encoded, emptyRun enabled, agrees⟩
      | true =>
        obtain ⟨unboundTarget, v2Unbound⟩ := writeAvailable
        obtain ⟨nextEnv, nextState, nextSlots, nextReads, source, encoding, machine, agreement, _, _⟩ :=
          GuardedWriteEffectStep.checked_active_writeCell_step ctx state types nextTypes sourceEnv
            complete current slots reads name ty expression condition validated operands agrees
            (by simpa [enabled] using sourceGuard) sameGuard before plan segment after compiled
            (suffix enabled) checked encoded distinct stateBound unboundTarget v2Unbound modulus
        exact ⟨nextEnv, nextState, nextSlots, nextReads, source, encoding, machine, agreement⟩
    | writeMap _ name keyTy valueTy key value =>
      have notPagedMap : ctx.pagedBindings.any
          (fun binding => binding.pages == name) = false := by
        cases pages : ctx.pagedBindings.any (fun binding => binding.pages == name) with
        | false => rfl
        | true =>
          obtain ⟨binding, member, pageMatch⟩ := List.any_eq_true.mp pages
          exact False.elim ((writeAvailable.2.1 binding member).2.2
            (beq_iff_eq.mp pageMatch).symm)
      cases enabled : active with
      | false =>
        cases validated
        exact ⟨sourceEnv, current, slots, reads,
          GuardedWriteSourceStep.run_inactive_writeMap ctx sourceEnv current name key value condition
            notPagedMap (by simpa [enabled] using sourceGuard),
          encoded, emptyRun enabled, agrees⟩
      | true =>
        obtain ⟨contextBindings, unboundTarget, v2Unbound⟩ := writeAvailable
        obtain ⟨nextEnv, nextState, nextSlots, nextReads, source, encoding, machine, agreement, _, _⟩ :=
          GuardedWriteEffectStep.checked_active_writeMap_step ctx state types nextTypes sourceEnv
            complete current slots reads name keyTy valueTy key value condition validated
            operands.1 operands.2 agrees (by simpa [enabled] using sourceGuard) sameGuard
            before plan segment after compiled (suffix enabled) checked encoded distinct stateBound
            contextBindings unboundTarget v2Unbound modulus
        exact ⟨nextEnv, nextState, nextSlots, nextReads, source, encoding, machine, agreement⟩

/-- Checked active chunks preserve the ordered typed source execution.
The compiled chunk determines the operations, and the validated prefix
ties its guard to the current source bindings. -/
theorem checked_effects_fold (ctx : EvalContext) (state : List StateDecl) (entry : Entrypoint)
    (items : List (Effect × Nat)) (types finalTypes : TypeEnv)
    (sourceEnv complete : EvalEnv) (current : LedgerState)
    (slots : List NativeState.Slot) (reads : List NativeState.Cell)
    (before plan : Impact.Plan) (offsets : List Nat) (chunks : List (List Impact.Op))
    (segments : List (Option Bool × List NativeState.Op)) (final : NativeState.Machine)
    (validated : GuardValidatedEffects state entry types items finalTypes)
    (availability : EffectAvailability ctx state entry (sourceEnv, current) before items)
    (noPagedMapWrites : MapWriteItemsDisjoint before.pagedBindings items)
    (compiled : GuardedEffectOperationChunks state entry.effectGuards items before plan offsets chunks)
    (evaluated : (items.zip chunks).mapM (fun (item, chunk) =>
      GuardedPlanExecution.evalChunk ctx complete (entry.effectGuardAt item.2) chunk) = .ok segments)
    (trace : GenericStateVM.RunsChunks (segments.map Prod.snd) ⟨[.vector slots], reads⟩ final)
    (scope : GuardedScalarReadEffects entry.effectGuards items)
    (operands : ∀ item ∈ items, ScalarOperands item.1)
    (candidates : ∀ item ∈ items, ReadCandidate item.1 complete)
    (inactive : ∀ item ∈ items, ∀ condition, entry.effectGuardAt item.2 = some condition →
      condition.eval ctx complete = .ok false → InactiveReadCandidate item.1 complete)
    (assertions : ∀ expression ∈ plan.guards, expression.eval ctx complete = .ok true)
    (agrees : AgreesOnTypes types sourceEnv complete)
    (encoded : GenericStateEncoding.encodeState state current = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length < Field.modulus) (modulus : ctx.modulus = Field.modulus) :
    ∃ finalEnv finalState finalSlots finalReads,
      GuardedSourceEffects.fold ctx entry.effectGuards items (sourceEnv, current) = .ok (finalEnv, finalState) ∧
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
    obtain ⟨headAvailability, tailAvailability⟩ := availability
    cases validated with
    | cons validatedHead validGuard validatedTail =>
      simp only [List.zip_cons_cons, List.mapM_cons, bind_ok] at evaluated
      obtain ⟨⟨activity, head⟩, headEvaluation, remaining, tailEvaluation, joined⟩ := evaluated
      cases joined
      cases trace with
      | cons _ _ _ middle _ firstRun restRun =>
        have headScope := scope item (by simp)
        have tailScope : GuardedScalarReadEffects entry.effectGuards rest :=
          fun found member => scope found (by simp [member])
        have headNoPaged : MapWriteTargetDisjoint before.pagedBindings item.1 := by
          apply noPagedMapWrites item.1
          simp
        have nextBindings := GuardedEffectPrefix.appendEffectWithActivity_pagedBindings
          state item.1 (entry.effectGuardAt item.2) before next
          (guardedScalarReadEffect_prefixScope headScope)
          (by simpa [GuardedEffectPrefix.ReadTraceNoPagedMapWrite,
            MapWriteTargetDisjoint] using headNoPaged) step
        have tailNoPaged : MapWriteItemsDisjoint next.pagedBindings rest := by
          intro found member
          change MapWriteTargetDisjoint next.pagedBindings found
          rw [nextBindings]
          apply noPagedMapWrites found
          simp [member]
        have assertionShape := GuardedPlanAssertions.appendEffectWithActivity_guarded_assertion_chunk
          state item.1 (entry.effectGuardAt item.2) headScope before next headNoPaged step
        have headAssertions : ∀ expression ∈ GuardedPlanAssertions.guardedEffectAssertionChunk
            (entry.effectGuardAt item.2) item.1 before.reads.length,
            expression.eval ctx complete = .ok true := by
          intro expression member
          apply assertions expression (assertion_prefix tail tailScope tailNoPaged expression ?_)
          rw [assertionShape]
          exact List.mem_append_right _ member
        obtain ⟨activation, segmentEvaluation⟩ := GuardedPlanExecution.evalChunk_success
          ctx complete (entry.effectGuardAt item.2) chunk activity head headEvaluation
        have exactSuffix : (if activity.getD true then
            (next.operations.drop before.operations.length).mapM
              (GenericStateOps.evalOp ctx complete) else .ok []) = .ok head := by
          rwa [operations, List.drop_left]
        obtain ⟨nextEnv, nextState, nextSlots, nextReads, firstStep, nextEncoded, middleShape, nextAgrees⟩ :=
          checked_step ctx state types _ item.1 (entry.effectGuardAt item.2) sourceEnv complete
            current slots reads before next head middle validatedHead headScope
            (operands item (by simp)) agrees (candidates item (by simp)) headAvailability validGuard
            (inactive item (by simp)) headAssertions step activity activation exactSuffix
            firstRun encoded distinct stateBound modulus
        subst middle
        obtain ⟨finalEnv, finalState, finalSlots, finalReads, restFold, finalEncoded, finalShape, finalAgrees⟩ :=
          ih _ finalTypes nextEnv nextState nextSlots nextReads remaining final validatedTail
            (tailAvailability _ _ (by simpa [GuardedSourceEffects.step] using firstStep) step)
            tailNoPaged tailEvaluation restRun tailScope
            (fun found member => operands found (by simp [member]))
            (fun found member => candidates found (by simp [member]))
            (fun found member => inactive found (by simp [member])) assertions nextAgrees nextEncoded
        refine ⟨finalEnv, finalState, finalSlots, finalReads, ?_, finalEncoded, finalShape, finalAgrees⟩
        rw [GuardedSourceEffects.fold_cons]
        change (runEffectsWithGuardsAndEnv ctx [item.1] [entry.effectGuardAt item.2]
          sourceEnv current >>= _) = _
        rw [firstStep]
        exact restFold

private theorem decoded_candidates (ctx : EvalContext) (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (base decoded : EvalEnv) (witness : Assignment)
    (lowered : Impact.lower state entry = .ok plan)
    (scope : GuardedScalarReadEffects entry.effectGuards entry.effects.zipIdx)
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
    (inactiveZero : ∀ item ∈ entry.effects.zipIdx, ∀ condition,
      entry.effectGuardAt item.2 = some condition →
      condition.eval ctx (base ++ decoded) = .ok false → match item.1 with
      | .readCell _ destination _ | .readMap _ destination _ _ _ =>
        witness ("%input_" ++ destination) = zero
      | _ => True) :
    ∀ item ∈ entry.effects.zipIdx, ReadCandidate item.1 (base ++ decoded) ∧
      (∀ condition, entry.effectGuardAt item.2 = some condition →
        condition.eval ctx (base ++ decoded) = .ok false →
        InactiveReadCandidate item.1 (base ++ decoded)) := by
  intro item present
  have member : item.1 ∈ entry.effects := by
    simpa only [List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) present
  have facts := readFacts item.1 member
  have skipped := inactiveZero item present
  rcases item with ⟨effect, index⟩
  cases effect <;> try exact ⟨True.intro, fun _ _ _ => True.intro⟩
  case readCell name destination ty =>
    obtain ⟨value, lookup, canonical, represented⟩ := GenericStateReadCandidates.readCell_candidate
      state entry plan base decoded witness name destination ty lowered scope member decodedReads
      distinctReads facts.1 facts.2.1 facts.2.2
    refine ⟨⟨value, lookup, canonical⟩, ?_⟩
    intro condition guard inactive
    obtain ⟨support, equal⟩ := candidate_is_default canonical
      (represented.trans (congrArg some (skipped condition guard inactive)))
    exact ⟨support, by simpa only [equal] using lookup⟩
  case readMap name destination keyTy ty key =>
    obtain ⟨value, lookup, canonical, represented⟩ := GenericStateReadCandidates.readMap_candidate
      state entry plan base decoded witness name destination keyTy ty key lowered scope member
      decodedReads distinctReads facts.1 facts.2.1 facts.2.2
    refine ⟨⟨value, lookup, canonical⟩, ?_⟩
    intro condition guard inactive
    obtain ⟨support, equal⟩ := candidate_is_default canonical
      (represented.trans (congrArg some (skipped condition guard inactive)))
    exact ⟨support, by simpa only [equal] using lookup⟩

/-- A checked run of an accepted scalar Impact plan preserves ordered guarded
source effects. Reads authenticate the decoded candidates against current state.
The caller supplies source availability, paged-map write disjointness, assertion
and inactive-lane checks from the accepted relation. -/
theorem lower_checked_guarded_effects (ctx : EvalContext) (state : List StateDecl)
    (entry : Entrypoint) (plan : Impact.Plan) (base decoded : EvalEnv)
    (witness : Assignment) (initial : LedgerState) (slots : List NativeState.Slot)
    (native : List NativeState.Op) (final : NativeState.Machine)
    (lowered : Impact.lower state entry = .ok plan)
    (admitted : ScalarStateEffects entry.effects)
    (scope : GuardedScalarReadEffects entry.effectGuards entry.effects.zipIdx)
    (noPagedMapWrites : MapWriteItemsDisjoint entry.pagedBindings entry.effects.zipIdx)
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
    (inactiveZero : ∀ item ∈ entry.effects.zipIdx, ∀ condition,
      entry.effectGuardAt item.2 = some condition →
      condition.eval (entryEffectContext ctx entry) (base ++ decoded) = .ok false → match item.1 with
      | .readCell _ destination _ | .readMap _ destination _ _ _ =>
        witness ("%input_" ++ destination) = zero
      | _ => True)
    (assertions : ∀ expression ∈ plan.guards,
      expression.eval (entryEffectContext ctx entry) (base ++ decoded) = .ok true)
    (initialAgreement : AgreesOnTypes (initialEffectTypeEnv entry) base (base ++ decoded))
    (encoded : GenericStateEncoding.encodeState state initial = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length < Field.modulus) (modulus : ctx.modulus = Field.modulus)
    (availability : ∀ inputPlan, inputPlan.pagedBindings = entry.pagedBindings →
      EffectAvailability (entryEffectContext ctx entry) state entry
        (base, initial) inputPlan entry.effects.zipIdx)
    (evaluated : GuardedPlanExecution.evalPlan
      (entryEffectContext ctx entry) (base ++ decoded) plan = .ok native)
    (checked : NativeState.run native ⟨[.vector slots], []⟩ = some final) :
    ∃ finalTypes finalEnv finalState finalSlots finalReads,
      runEffectsWithGuardsAndEnv (entryEffectContext ctx entry)
        entry.effects entry.effectGuards base initial =
        .ok (finalEnv, finalState) ∧
      GenericStateEncoding.encodeState state finalState = some finalSlots ∧
      final = ⟨[.vector finalSlots], finalReads⟩ ∧
      AgreesOnTypes finalTypes finalEnv (base ++ decoded) ∧
      GuardValidatedEffects state entry (initialEffectTypeEnv entry) entry.effects.zipIdx finalTypes ∧
      ∀ output ∈ entry.returns, output.value.validate stateEffectCaps finalTypes = .ok () := by
  let effectCtx := entryEffectContext ctx entry
  obtain ⟨finalTypes, validated, returns⟩ :=
    lower_validated_guarded_effects_and_returns state entry plan lowered admitted
  obtain ⟨offsets, inputPlan, chunks, _, groups, publicReads, _, _, inputBindings,
    compiled, _, effectEvaluated, _, _, trace⟩ :=
    GuardedPlanTrace.lower_checked_effect_chunks state entry plan effectCtx (base ++ decoded)
      native slots final lowered scope noPagedMapWrites publicCompatible evaluated assertions checked
  have admittedOperand : ∀ item ∈ entry.effects.zipIdx, ScalarOperands item.1 := by
    intro item present
    apply operands
    simpa only [List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) present
  have facts := decoded_candidates effectCtx state entry plan base decoded witness lowered
    scope decodedReads distinctReads readFacts inactiveZero
  have scopedAvailability : EffectAvailability effectCtx state entry
      (base, initial) inputPlan entry.effects.zipIdx := by
    simpa [effectCtx] using availability inputPlan inputBindings
  have noPagedInput : MapWriteItemsDisjoint inputPlan.pagedBindings entry.effects.zipIdx := by
    rw [inputBindings]
    exact noPagedMapWrites
  obtain ⟨finalEnv, finalState, finalSlots, finalReads, folded, finalEncoded, layout, agrees⟩ :=
    checked_effects_fold effectCtx state entry entry.effects.zipIdx (initialEffectTypeEnv entry)
      finalTypes base (base ++ decoded) initial slots publicReads inputPlan plan offsets chunks groups
      final validated scopedAvailability noPagedInput compiled effectEvaluated trace scope admittedOperand
      (fun item member => (facts item member).1) (fun item member => (facts item member).2)
      assertions initialAgreement encoded distinct stateBound modulus
  refine ⟨finalTypes, finalEnv, finalState, finalSlots, finalReads, ?_, finalEncoded, layout,
    agrees, validated, returns⟩
  have guardLength := lower_guard_metadata_valid state entry plan lowered
  have pageTargetsSafe := guarded_fold_success_page_write_target_safe effectCtx
    entry.effectGuards (entry.effects.zipIdx) (base, initial) (finalEnv, finalState)
    scope folded
  have pagePreflight := GuardedSourceEffects.guardedPageWritePreflight_ok_of_targetSafe
    effectCtx entry.effectGuards (entry.effects.zipIdx) pageTargetsSafe
  rw [GuardedSourceEffects.runEffectsWithGuardsAndEnv_eq_fold effectCtx entry.effects
    entry.effectGuards (base, initial) (by simpa using guardLength) scope pagePreflight]
  exact folded

end Noctium.Verification.GuardedStateEffectFold
