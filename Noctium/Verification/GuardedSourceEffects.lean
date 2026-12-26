import Noctium.Verification.SourceEffects
import Noctium.Verification.GenericStateCheckedReadTrace

namespace Noctium.Verification.GuardedSourceEffects

open Backend
open Noctium.Verification.GenericStateCheckedReadTrace
open Noctium.Verification.SourceEffects

abbrev Frame := SourceEffects.Frame

/-- One indexed guarded effect, evaluated by the production source runner. -/
def step (ctx : EvalContext) (guard : Option (Expr .bool)) (effect : Effect)
    (frame : Frame) : Except String Frame :=
  runEffectsWithGuardsAndEnv ctx [effect] [guard] frame.1 frame.2

/-- Evaluate indexed effects in order, selecting guards with the same
out-of-range-to-none rule as the entrypoint source runner. -/
def fold (ctx : EvalContext) (guards : List (Option (Expr .bool)))
    (items : List (Effect × Nat)) (frame : Frame) : Except String Frame :=
  items.foldlM (fun frame item =>
    step ctx (guards[item.2]?.getD none) item.1 frame) frame

@[simp] theorem fold_nil (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (frame : Frame) :
    fold ctx guards [] frame = .ok frame := rfl

theorem fold_cons (ctx : EvalContext) (guards : List (Option (Expr .bool)))
    (item : Effect × Nat) (items : List (Effect × Nat)) (frame : Frame) :
    fold ctx guards (item :: items) frame =
      (step ctx (guards[item.2]?.getD none) item.1 frame).bind
        (fold ctx guards items) := rfl

private theorem forIn_agree_on {α β ε : Type} (items : List α) (current : β)
    (left right : α → β → Except ε (ForInStep β))
    (same : ∀ item ∈ items, ∀ frame, left item frame = right item frame) :
    forIn items current left = forIn items current right := by
  induction items generalizing current with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.forIn_cons, same head (by simp)]
    congr 1
    funext step
    cases step with
    | done frame => rfl
    | yield frame => exact ih frame (fun item member => same item (by simp [member]))

theorem step_unguarded (ctx : EvalContext) (effect : Effect) (frame : Frame) :
    step ctx none effect frame = SourceEffects.step ctx effect frame := by
  simp [step, SourceEffects.step, runEffectsWithGuardsAndEnv, List.zipIdx]

theorem step_guard_error (ctx : EvalContext) (condition : Expr .bool) (effect : Effect)
    (frame : Frame) (message : String)
    (supported : GuardedScalarReadEffect (some condition) effect)
    (failed : condition.eval ctx frame.1 = .error message) :
    step ctx (some condition) effect frame = .error message := by
  cases supported with
  | require _ required =>
    simpa [step] using
      Noctium.runEffectsWithGuardsAndEnv_singleton_guard_error_require
        ctx frame.1 frame.2 condition required message failed
  | readCell _ name destination ty =>
    simpa [step] using
      Noctium.runEffectsWithGuardsAndEnv_singleton_guard_error_readCell
        ctx frame.1 frame.2 condition name destination ty message failed
  | readMap _ name destination keyTy valueTy key =>
    simpa [step] using
      Noctium.runEffectsWithGuardsAndEnv_singleton_guard_error_readMap
        ctx frame.1 frame.2 condition name destination keyTy valueTy key message failed
  | writeCell _ name ty value =>
    simpa [step] using
      Noctium.runEffectsWithGuardsAndEnv_singleton_guard_error_writeCell
        ctx frame.1 frame.2 condition name ty value message failed
  | writeMap _ name keyTy valueTy key value =>
    simpa [step] using
      Noctium.runEffectsWithGuardsAndEnv_singleton_guard_error_writeMap
        ctx frame.1 frame.2 condition name keyTy valueTy key value message failed

private theorem all_none_guard_at (guards : List (Option (Expr .bool)))
    (allNone : guards.all Option.isNone = true) (index : Nat) :
    guards[index]?.getD none = none := by
  induction guards generalizing index with
  | nil => simp
  | cons guard rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allNone
    cases index with
    | zero => cases guard <;> simp_all [Option.isNone]
    | succ index => simpa using ih allNone.2 index

private theorem fold_eq_sourceFold (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (items : List (Effect × Nat))
    (frame : Frame) (allNone : guards.all Option.isNone = true) :
    fold ctx guards items frame = SourceEffects.fold ctx (items.map Prod.fst) frame := by
  induction items generalizing frame with
  | nil => rfl
  | cons item rest ih =>
    have headGuard := all_none_guard_at guards allNone item.2
    rw [fold_cons, headGuard, step_unguarded]
    simp only [List.map_cons]
    rw [SourceEffects.fold_cons]
    have tailEq : fold ctx guards rest = SourceEffects.fold ctx (List.map Prod.fst rest) := by
      funext current
      exact ih current
    exact congrArg (fun tail => (SourceEffects.step ctx item.1 frame).bind tail) tailEq

set_option maxHeartbeats 1000000 in
theorem runEffectsWithGuardsAndEnv_eq_fold (ctx : EvalContext)
    (effects : List Effect) (guards : List (Option (Expr .bool)))
    (frame : Frame)
    (metadataValid : guards.isEmpty ∨ guards.length = effects.length)
    (scope : GuardedScalarReadEffects guards (effects.zipIdx)) :
    runEffectsWithGuardsAndEnv ctx effects guards frame.1 frame.2 =
      fold ctx guards (effects.zipIdx) frame := by
  rcases metadataValid with empty | lengths
  · have guardsNil : guards = [] := by
      cases guards with
      | nil => rfl
      | cons guard rest => simp at empty
    subst guards
    calc
      runEffectsWithGuardsAndEnv ctx effects [] frame.1 frame.2 =
          SourceEffects.fold ctx effects frame := by
        simp [runEffectsWithGuardsAndEnv, SourceEffects.runEffectsWithEnv_eq_fold]
      _ = fold ctx [] (effects.zipIdx) frame := by
        rw [fold_eq_sourceFold ctx [] (effects.zipIdx) frame rfl]
        simp
  · have valid : (guards.isEmpty || guards.length == effects.length) = true := by
      simp [lengths]
    change (do
      unless guards.isEmpty || guards.length == effects.length do
        throw "effect guard metadata length mismatch"
      if guards.all Option.isNone then
        runEffectsWithEnv ctx effects frame.1 frame.2
      else
        (show Except String Frame from _)) =
      fold ctx guards (effects.zipIdx) frame
    rw [valid]
    cases allNone : guards.all Option.isNone with
    | true =>
      rw [ite_eq_left (by decide : true = true)]
      calc
        runEffectsWithEnv ctx effects frame.1 frame.2 = SourceEffects.fold ctx effects frame :=
          SourceEffects.runEffectsWithEnv_eq_fold ctx effects frame.1 frame.2
        _ = fold ctx guards (effects.zipIdx) frame := by
          rw [fold_eq_sourceFold ctx guards (effects.zipIdx) frame allNone]
          exact (congrArg (fun items => SourceEffects.fold ctx items frame)
            (List.zipIdx_map_fst 0 effects)).symm
    | false =>
      rw [ite_eq_right (by decide : ¬ (false = true))]
      change ((forIn (m := Except String) (effects.zipIdx) frame
        (_ : (Effect × Nat) → Frame → Except String (ForInStep Frame))) >>= fun
          (suffix : Frame) => (pure (suffix.1, suffix.2) : Except String Frame)) = _
      have project : (fun (suffix : Frame) =>
          (pure (suffix.1, suffix.2) : Except String Frame)) =
          (pure : Frame → Except String Frame) := by
        funext suffix
        cases suffix
        rfl
      rw [project, bind_pure]

      let desiredCallback : (Effect × Nat) → Frame →
          Except String (ForInStep Frame) := fun item current =>
        ForInStep.yield <$> step ctx (guards[item.2]?.getD none) item.1 current
      refine Eq.trans (b := forIn (effects.zipIdx) frame desiredCallback) ?_ ?_
      · apply forIn_agree_on
        intro item member current
        rcases item with ⟨effect, position⟩
        have admitted := scope (effect, position) member
        dsimp only [desiredCallback, Prod.fst, Prod.snd] at admitted ⊢
        generalize gateAt : guards[position]?.getD none = gate at admitted ⊢
        cases admitted with
        | unguarded scalar =>
          rw [step_unguarded]
          cases scalar with
          | readCell name destination ty =>
            rw [Noctium.runGuardedEffectStep_unguarded_readCell]
            simp [SourceEffects.step, Except.map, Functor.map]
          | readMap name destination keyTy valueTy key =>
            rw [Noctium.runGuardedEffectStep_unguarded_readMap]
            simp [SourceEffects.step, Except.map, Functor.map]
          | requireAbsent name keyTy key =>
            rw [Noctium.runGuardedEffectStep_unguarded_requireAbsent]
            simp [SourceEffects.step, Except.map, Functor.map]
          | require required =>
            rw [Noctium.runGuardedEffectStep_unguarded_require]
            simp [SourceEffects.step, Except.map, Functor.map]
          | writeCell name ty value =>
            rw [Noctium.runGuardedEffectStep_unguarded_writeCell]
            simp [SourceEffects.step, Except.map, Functor.map]
          | writeMap name keyTy valueTy key value =>
            rw [Noctium.runGuardedEffectStep_unguarded_writeMap]
            simp [SourceEffects.step, Except.map, Functor.map]

        | require condition required =>
          simp [step, runEffectsWithGuardsAndEnv, List.zipIdx, List.all,
            List.isEmpty, List.length, List.forIn_cons, List.forIn_nil,
            Option.isNone, Option.getD, Option.isSome,
            Bind.bind, Except.bind, Pure.pure,
            Except.pure, Functor.map, Except.map] <;>
            split <;> simp_all
        | readCell condition name destination ty =>
          simp [step, runEffectsWithGuardsAndEnv, List.zipIdx, List.all,
            List.isEmpty, List.length, List.forIn_cons, List.forIn_nil,
            Option.isNone, Option.getD, Option.isSome,
            Bind.bind, Except.bind, Pure.pure,
            Except.pure, Functor.map, Except.map] <;>
            split <;> simp_all
        | readMap condition name destination keyTy valueTy key =>
          simp [step, runEffectsWithGuardsAndEnv, List.zipIdx, List.all,
            List.isEmpty, List.length, List.forIn_cons, List.forIn_nil,
            Option.isNone, Option.getD, Option.isSome,
            Bind.bind, Except.bind, Pure.pure,
            Except.pure, Functor.map, Except.map] <;>
            split <;> simp_all
        | writeCell condition name ty value =>
          simp [step, runEffectsWithGuardsAndEnv, List.zipIdx, List.all,
            List.isEmpty, List.length, List.forIn_cons, List.forIn_nil,
            Option.isNone, Option.getD, Option.isSome,
            Bind.bind, Except.bind, Pure.pure,
            Except.pure, Functor.map, Except.map] <;>
            split <;> simp_all
        | writeMap condition name keyTy valueTy key value =>
          simp [step, runEffectsWithGuardsAndEnv, List.zipIdx, List.all,
            List.isEmpty, List.length, List.forIn_cons, List.forIn_nil,
            Option.isNone, Option.getD, Option.isSome,
            Bind.bind, Except.bind, Pure.pure,
            Except.pure, Functor.map, Except.map] <;>
            split <;> simp_all
      · dsimp only [desiredCallback]
        rw [List.forIn_yield_eq_foldlM]
        simp [fold]

end Noctium.Verification.GuardedSourceEffects
