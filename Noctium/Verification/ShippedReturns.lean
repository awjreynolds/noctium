import Noctium.Verification.GenericStateConverseNativeTrace
import Noctium.Verification.GuardedReturnTypeFrame
import Noctium.Verification.GuardedStateEffectFold
import Noctium.Verification.ScalarLedgerSourceReturns

/-! Facts about returned values that witness construction needs. A successful
source run evaluates its returns after the effects. The emitted relation
evaluates them over the plan's read values instead, so each return has to
validate and evaluate there as well. -/

namespace Noctium.Verification.ShippedReturns

open Backend ScalarNormalization
open NativeRelation (scalar zero)
open GenericStateCheckedReadTrace (GuardedScalarReadEffects)
open GenericStateEffectValidation
open GenericStatePrefixEnvironment (AgreesOnTypes)
open ScalarGuardedPlanAdmission (ScalarEffect)

private theorem bind_unit_ok {α : Type} {first : Except String Unit}
    {next : Unit → Except String α} {result : α} :
    (first >>= next) = .ok result ↔ first = .ok () ∧ next () = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem bind_mono {first first' : Except String Unit}
    {next next' : Unit → Except String Unit}
    (head : first = .ok () → first' = .ok ()) (tail : next () = .ok () → next' () = .ok ()) :
    (first >>= next) = .ok () → (first' >>= next') = .ok () := by
  simp only [bind_unit_ok]
  exact fun valid => ⟨head valid.1, tail valid.2⟩

private theorem ite_mono {condition : Prop} [Decidable condition]
    {yes yes' no no' : Except String Unit}
    (left : yes = .ok () → yes' = .ok ()) (right : no = .ok () → no' = .ok ()) :
    (if condition then yes else no) = .ok () → (if condition then yes' else no') = .ok () := by
  split
  · exact left
  · exact right

/-- Validation of a scalar expression survives any change of type environment
that keeps the names it can resolve. -/
theorem validate_mono (caps : Capabilities) {ty : Ty} {expression : Expr ty}
    (admitted : ScalarExpression expression) :
    ∀ {small large : TypeEnv},
      (∀ name found, small.lookup name = some found → large.lookup name = some found) →
      expression.validate caps small = .ok () → expression.validate caps large = .ok () := by
  induction admitted with
  | ref name scalarType =>
    intro small large included valid
    cases found : small.lookup name with
    | none => cases scalarType <;> simp [Expr.validate, found, bind_unit_ok] at valid
    | some ty =>
      cases scalarType <;> simpa only [Expr.validate, found, included name ty found] using valid
  | letE name value body sourceScalar _ _ valueIH bodyIH =>
    intro small large included valid
    simp only [Expr.validate, bind_unit_ok] at valid ⊢
    refine ⟨valueIH included valid.1, bodyIH ?_ valid.2⟩
    intro label found lookup
    rw [List.lookup_cons] at lookup ⊢
    split <;> simp_all
  | _ =>
    intro small large included
    simp only [Expr.validate]
    repeat' first
      | exact id
      | solve_by_elim
      | apply bind_mono
      | apply ite_mono

/-- Without paged bindings, every scalar effect finds its declared storage. -/
theorem availability_of_no_paged_bindings (ctx : EvalContext) (state : List StateDecl)
    (ep : Entrypoint) (frame : SourceEffects.Frame) (before : Impact.Plan)
    (items : List (Effect × Nat)) (ctxEmpty : ctx.pagedBindings = [])
    (ctxV2Empty : ctx.pagedBindingsV2 = []) (planEmpty : before.pagedBindings = [])
    (scope : GuardedScalarReadEffects ep.effectGuards items) :
    GuardedStateEffectFold.EffectAvailability ctx state ep frame before items := by
  induction items generalizing frame before with
  | nil => trivial
  | cons item rest ih =>
    have headScope : GenericStateCheckedReadTrace.GuardedScalarReadEffect
        (ep.effectGuardAt item.2) item.1 := by
      simpa [Entrypoint.effectGuardAt] using scope item (by simp)
    refine ⟨?_, fun nextFrame nextPlan _ appended => ih nextFrame nextPlan ?_
      fun later inside => scope later (List.mem_cons_of_mem _ inside)⟩
    · rcases item with ⟨effect, index⟩
      dsimp only at headScope ⊢
      cases found : ep.effectGuardAt index with
      | none =>
        rw [found] at headScope
        cases headScope with
        | unguarded scalar =>
          cases scalar <;>
            simp [GuardedStateEffectFold.GuardedEffectStepAvailability,
              GenericStateEffectStep.SourceReadAvailable,
              GenericStateEffectStep.SourceWriteAvailable, ctxEmpty, ctxV2Empty, planEmpty]
      | some condition =>
        rw [found] at headScope
        cases headScope <;>
          simp [GuardedStateEffectFold.GuardedEffectStepAvailability,
            GuardedStateEffectFold.GuardedWriteTargetAvailable,
            GenericStateEffectStep.SourceReadAvailable, ctxEmpty, ctxV2Empty, planEmpty]
    · rw [GuardedEffectPrefix.appendEffectWithActivity_pagedBindings state item.1
        (ep.effectGuardAt item.2) before nextPlan
        (GenericStateCheckedReadTrace.guardedScalarReadEffect_prefixScope headScope)
        (by cases item.1 <;> simp [GuardedEffectPrefix.ReadTraceNoPagedMapWrite, planEmpty])
        appended, planEmpty]

private theorem seeded_bound {ty : Ty} {value : ty.Denote} (scalarType : ScalarType ty)
    (canonical : Canonical ty value) :
    (scalar (number scalarType value)).val ≤ Native.sourceMaximum ty := by
  have bounded : number scalarType value < Field.modulus := by
    cases scalarType <;> exact canonical.1
  rw [show (scalar (number scalarType value)).val = number scalarType value from
    Nat.mod_eq_of_lt bounded]
  cases scalarType with
  | native => exact Nat.le_sub_one_of_lt bounded
  | bool => cases value <;> simp [number, Native.sourceMaximum]
  | uint maximum => exact canonical.2.2

/-- The returns of a successful call validate against the compiled plan's
types and keep their values when evaluated over the plan's read values.
`checked` is a run of the plan on the same seed, `assertions` says its guards
hold there, and `inactiveZero` that a skipped read was seeded with zero. -/
theorem returns_in_plan (state : List StateDecl) (ep : Entrypoint) (plan : Impact.Plan)
    (ctx : EvalContext) (base readValues finalEnv returned : EvalEnv)
    (seed : NativeRelation.Assignment) (initial next : LedgerState) (slots : List NativeState.Slot)
    (native : List NativeState.Op) (final : NativeState.Machine)
    (planAccepted : Impact.lower state ep = .ok plan)
    (effects : ∀ effect ∈ ep.effects, ScalarEffect state effect)
    (scalarReturns : ∀ item ∈ ep.returns, ScalarExpression item.value)
    (modulus : ctx.modulus = Field.modulus)
    (publicCompatible : ∀ input ∈ ep.circuit.inputs, Impact.publicInputScalarCompatible input)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (baseAgrees : AgreesOnTypes (initialEffectTypeEnv ep) base (base ++ readValues))
    (fresh : ∀ descriptor ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs),
      base.lookup descriptor.name = none)
    (seeded : ∀ descriptor ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs),
      ∃ (value : descriptor.ty.Denote) (scalarType : ScalarType descriptor.ty),
        Canonical descriptor.ty value ∧
        seed ("%input_" ++ descriptor.name) = scalar (number scalarType value))
    (decoded : GenericStateInputValues.decodeReads
      (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)) seed = .ok readValues)
    (inactiveZero : ∀ item ∈ ep.effects.zipIdx, ∀ condition,
      ep.effectGuardAt item.2 = some condition →
      condition.eval {ctx with
        pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
          (base ++ readValues) = .ok _root_.Bool.false →
      match item.1 with
      | .readCell _ destination _ | .readMap _ destination _ _ _ =>
        seed ("%input_" ++ destination) = zero
      | _ => True)
    (assertions : ∀ guard ∈ plan.guards, guard.eval {ctx with
      pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
        (base ++ readValues) = .ok _root_.Bool.true)
    (evaluated : GuardedPlanExecution.evalPlan {ctx with
      pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
        (base ++ readValues) plan = .ok native)
    (checked : NativeState.run native ⟨[.vector slots], []⟩ = some final)
    (source : runEffectsWithGuardsAndEnv {ctx with
      pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
        ep.effects ep.effectGuards base initial = .ok (finalEnv, next))
    (returns : ep.evalReturns {ctx with
      pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
        finalEnv = .ok returned) :
    (∀ item ∈ ep.returns,
      item.value.validate Capabilities.crypto (plan.typeEnvironment ep) = .ok ()) ∧
    ep.returns.mapM (evalOutput {ctx with
      pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
        (base ++ readValues)) = .ok returned := by
  let effectCtx := {ctx with
    pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
  have noBindings := GenericStateAcceptedSoundness.lower_no_paged_bindings state ep plan
    planAccepted
  have noBindingsV2 :=
    GenericStateAcceptedSoundness.lower_no_paged_bindings_v2 state ep plan planAccepted
  have noPagedWrites : GenericStateCheckedReadTrace.MapWriteItemsDisjoint ep.pagedBindings
      ep.effects.zipIdx := by
    rw [noBindings]
    intro effect _
    cases effect <;>
      simp [GenericStateCheckedReadTrace.MapWriteTargetDisjoint,
        GuardedEffectPrefix.ReadTraceNoPagedMapWrite]
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope state ep plan
    planAccepted effects
  obtain ⟨plain, _, distinct⟩ :=
    ScalarGuardedReadAdmission.lower_read_admission state ep plan planAccepted effects
  have readFacts := ScalarEffectReadFacts.lower_read_facts state ep plan base seed planAccepted
    scope fresh (fun descriptor inside => (plain descriptor inside).2.2) (by
      intro descriptor inside
      obtain ⟨value, scalarType, canonical, field⟩ := seeded descriptor inside
      rw [field]
      exact seeded_bound scalarType canonical)
  obtain ⟨finalTypes, sourceEnv, _, _, _, ran, _, _, agrees, validated, valid⟩ :=
    GuardedStateEffectFold.lower_checked_guarded_effects ctx state ep plan base readValues seed
      initial slots native final planAccepted
      (ScalarGuardedActivityAdmission.scalar_state_effects_of_admitted state ep.effects effects)
      scope noPagedWrites
      (fun effect inside => GuardedScalarOperands.of_admitted (effects effect inside))
      publicCompatible decoded distinct readFacts inactiveZero assertions baseAgrees
      admittedState.encoded admittedState.distinctDeclarations admittedState.slotBound modulus
      (fun inputPlan inputBindings => availability_of_no_paged_bindings effectCtx state ep
        (base, initial) inputPlan ep.effects.zipIdx noBindings noBindingsV2
        (inputBindings.trans noBindings) scope)
      evaluated checked
  cases Except.ok.inj (ran.symm.trans source)
  have crypto : ∀ item ∈ ep.returns,
      item.value.validate Capabilities.crypto finalTypes = .ok () := by
    intro item inside
    rw [← GenericStateCaps.expr_validate_source_crypto]
    exact valid item inside
  exact ⟨fun item inside => validate_mono _ (scalarReturns item inside)
      (GuardedReturnTypeFrame.final_types_in_plan state ep plan finalTypes planAccepted effects
        scope validated) (crypto item inside),
    ScalarLedgerSourceReturns.evalReturns_transport effectCtx ep finalEnv (base ++ readValues)
      finalTypes returned agrees crypto returns⟩

end Noctium.Verification.ShippedReturns
