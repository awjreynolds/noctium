import Noctium.Verification.EntryAccept

namespace Noctium.Verification.Entry

syntax "accept_fits" : tactic
syntax "accept_lookup" : tactic
syntax "accept_value" : tactic
syntax "accept_condition" : tactic
syntax "accept_guard" : tactic
syntax "accept_effect" : tactic
syntax "accept_effects" : tactic
syntax "accept_parts" : tactic

macro_rules
  | `(tactic| accept_fits) => `(tactic| first
    | rfl
    | assumption
    | (simp only [entry_fact, Nat.reduceLeDiff, *]; first | done | decide | assumption | omega)
    | fail "accept_entry needs the range of this value as a fact in the context")

macro_rules
  | `(tactic| accept_lookup) => `(tactic| first
    | assumption
    | rfl
    | (simp only [entry_fact, ↓reduceIte, String.reduceEq]; first | done | assumption | rfl)
    | fail "accept_entry needs this stored value as a fact in the context")

macro_rules
  | `(tactic| accept_condition) => `(tactic| first
    | rfl
    | assumption
    | (simp [*]; first | done | decide)
    | fail "accept_entry needs this assert as a fact in the context")

macro_rules
  | `(tactic| accept_guard) => `(tactic| first
    | accept_value
    | (apply known_as
       · accept_value
       · accept_condition))

open Lean Elab Tactic Meta

def goalCall : TacticM Lean.Expr := withMainContext do
  let some (_, call, _) := (← instantiateMVars (← getMainTarget)).eq? |
    throwError "accept_entry expects a step that succeeds"
  return call

elab_rules : tactic
  | `(tactic| accept_value) => withMainContext do
    let call ← goalCall
    unless call.isAppOfArity ``Expr.eval 4 do throwError "accept_entry expects an expression"
    let expression ← whnf (call.getArg! 3)
    let some head := expression.getAppFn.constName? | throwError "no normal form of {expression}"
    let script ← match head with
      | ``Expr.ref => `(tactic| first
        | assumption
        | (apply known_there
           · rfl
           · accept_value)
        | (apply known_here; accept_fits))
      | ``Expr.bool => `(tactic| exact known_bool)
      | ``Expr.bytes32Literal => `(tactic| exact known_bytes32Literal (by rfl))
      | ``Expr.disclose => `(tactic| (apply known_disclose; accept_value))
      | ``Expr.boolAnd => `(tactic| (apply known_boolAnd <;> accept_value))
      | ``Expr.uint => `(tactic| (
        apply known_uint
        first
        | exact fits_uint.mpr ⟨by decide, by decide,
            Nat.lt_of_lt_of_eq (m := Field.modulus) (by decide +kernel) (Eq.symm (by assumption))⟩
        | accept_fits))
      | ``Expr.native => `(tactic| (apply known_native; accept_fits))
      | ``Expr.ult => `(tactic| (apply known_ult <;> accept_value))
      | ``Expr.letE => `(tactic| (apply known_let <;> accept_value))
      | ``Expr.copyValue => `(tactic| (apply known_copy; accept_value))
      | ``Expr.assertE => `(tactic| (apply known_assert; accept_value; accept_condition; accept_value))
      | ``Expr.eq => `(tactic| (
        first | apply known_eq_uint | apply known_eq_bool | apply known_eq_native
        all_goals accept_value))
      | ``Expr.cast => `(tactic| (
        first | apply known_cast_uint | apply known_cast_native | apply known_cast_field
        accept_value
        accept_fits))
      | ``Expr.usub => `(tactic| (apply known_usub; accept_value; accept_value; omega; accept_fits))
      | ``Expr.uadd => `(tactic| (apply known_uadd; accept_value; accept_value; accept_fits))
      | ``Expr.umul => `(tactic| (apply known_umul; accept_value; accept_value; accept_fits))
      | ``Expr.add => `(tactic| (apply known_add; accept_value; accept_value; accept_condition))
      | ``Expr.mul => `(tactic| (apply known_mul; accept_value; accept_value; accept_condition))
      | ``Expr.sub => `(tactic| (apply known_sub; accept_value; accept_value; accept_condition))
      | ``Expr.boolOr => `(tactic| (apply known_boolOr <;> accept_value))
      | ``Expr.boolXor => `(tactic| (apply known_boolXor <;> accept_value))
      | ``Expr.select => `(tactic| first
        | (
        apply known_key
        · first | rfl | assumption
        · accept_value
        · accept_value
        · accept_fits
        · accept_fits)
        | (apply known_select <;> accept_value))
      | ``Expr.persistentHash32 => `(tactic| (
        apply known_persistentHash32
        · accept_value
        · first | assumption | fail "accept_entry needs the digest as a fact in the context"
        · accept_fits))
      | _ => throwError "accept_entry has no rule for the expression \
          '{head.componentsRev.head!}' in{indentExpr expression}"
    evalTactic script
  | `(tactic| accept_effect) => withMainContext do
    let call ← goalCall
    unless call.isAppOfArity ``runEffectsWithGuardsAndEnv 6 do
      throwError "accept_entry expects one effect"
    let effect ← whnf ((← whnf (call.getArg! 1)).getArg! 1)
    let guard_ ← whnf ((← whnf (call.getArg! 2)).getArg! 1)
    let some head := effect.getAppFn.constName? | throwError "no normal form of {effect}"
    let script ← match head, guard_.isAppOf ``Option.none with
      | ``Effect.readMap, true => `(tactic| (
        apply accept_plain
        apply accept_readMap
        · accept_value
        · accept_lookup
        · accept_lookup
        · accept_fits))
      | ``Effect.writeMap, true => `(tactic| (
        apply accept_plain
        apply accept_writeMap
        · accept_value
        · accept_value
        · accept_lookup
        · first | assumption | simp [TypedRows]))
      | ``Effect.readMember, true => `(tactic| (
        apply accept_plain
        apply accept_member
        · accept_value
        · accept_lookup
        · first | assumption | simp [TypedRows]))
      | ``Effect.requireAbsent, true => `(tactic| (
        apply accept_plain
        apply accept_absent
        · accept_value
        · accept_lookup
        · accept_lookup))
      | ``Effect.readCell, true => `(tactic| (
        apply accept_plain
        apply accept_readCell
        · accept_lookup
        · accept_fits))
      | ``Effect.require, true => `(tactic| (
        apply accept_plain
        apply accept_require
        · accept_value
        · accept_condition))
      | ``Effect.writeCell, true => `(tactic| (
        apply accept_plain
        apply accept_writeCell
        · accept_lookup
        · accept_fits
        · accept_value))
      | ``Effect.readCell, false => `(tactic| (
        apply accept_readCell_when
        · accept_value
        · accept_lookup
        · accept_fits
        · rfl))
      | ``Effect.require, false => `(tactic| (
        first
        | (apply runEffectsWithGuardsAndEnv_singleton_inactive_require
           · accept_guard)
        | (rw [runEffectsWithGuardsAndEnv_singleton_active_require _ _ _ _ _ (by accept_guard)]
           apply accept_require
           · accept_value
           · accept_condition)))
      | ``Effect.writeCell, false => `(tactic| (
        first
        | (apply runEffectsWithGuardsAndEnv_singleton_inactive_writeCell
           · accept_guard)
        | (rw [runEffectsWithGuardsAndEnv_singleton_active_writeCell _ _ _ _ _ _ _ (by accept_guard)]
           apply accept_writeCell
           · accept_lookup
           · accept_fits
           · accept_value)))
      | ``Effect.writeMap, false => `(tactic| (
        first
        | (apply runEffectsWithGuardsAndEnv_singleton_inactive_writeMap
           · accept_guard)
        | (rw [runEffectsWithGuardsAndEnv_singleton_active_writeMap _ _ _ _ _ _ _ _ _ (by accept_guard)]
           apply accept_writeMap
           · accept_value
           · accept_value
           · accept_lookup
           · first | assumption | simp [TypedRows])))
      | ``Effect.readMap, false => `(tactic| (
        first
        | (apply runEffectsWithGuardsAndEnv_singleton_inactive_readMap
           · accept_guard
           · rfl)
        | (rw [runEffectsWithGuardsAndEnv_singleton_active_readMap _ _ _ _ _ _ _ _ _ (by accept_guard)]
           apply accept_readMap
           · accept_value
           · accept_lookup
           · accept_lookup
           · accept_fits)))
      | _, plain => throwError "accept_entry has no rule for the effect \
          '{head.componentsRev.head!}'{if plain then "" else " under a 'when' condition"}: \
          {indentExpr effect}"
    evalTactic script

def acceptPart (predicate : Name) : TacticM (Option (TSyntax `tactic)) := do
  match predicate with
  | ``Given => `(tactic| (
    apply given_cons
    case known => accept_value
    case fits => accept_fits))
  | ``ConstraintsHold => `(tactic| (
    apply constraints_cons
    case known => accept_value
    case good => accept_condition))
  | ``Yields => `(tactic| (apply yields_cons; case known => accept_value))
  | ``Answers => `(tactic| (
    apply answers_cons
    case known => accept_value
    case fits => accept_fits))
  | _ => return none

elab_rules : tactic
  | `(tactic| accept_effects) => do
    let guards ← withMainContext do whnf ((← goalCall).getArg! 2)
    if guards.isAppOf ``List.nil then evalTactic (← `(tactic| apply accept_unguarded))
    repeat
      let effects ← withMainContext do whnf ((← goalCall).getArg! 1)
      let guards ← withMainContext do whnf ((← goalCall).getArg! 2)
      unless effects.isAppOf ``List.nil == guards.isAppOf ``List.nil do
        throwError "accept_entry needs one guard for each effect, or no guard list"
      if effects.isAppOf ``List.nil then break
      evalTactic (← `(tactic| apply accept_step))
      evalTactic (← `(tactic| case first => accept_effect))
      evalTactic (← `(tactic| case long => first
        | rfl
        | fail "accept_entry needs one guard for each effect, or no guard list"))
    evalTactic (← `(tactic| exact accept_nil))
  | `(tactic| accept_parts) => do
    repeat
      let goal ← instantiateMVars (← getMainTarget)
      let parts ← withMainContext do whnf (goal.getArg! 2)
      if parts.isAppOf ``List.nil then break
      let some script ← acceptPart goal.getAppFn.constName! | throwError "no parts in {goal}"
      evalTactic script
    evalTactic (← `(tactic| first
      | exact given_nil | exact constraints_nil | exact yields_nil | exact answers_nil))

elab "accept_entry" : tactic => completely do
  evalTactic (← `(tactic| (
    apply Exists.intro
    apply accept_run
    · first
      | rfl
      | assumption
      | fail "accept_entry needs ctx.modulus = Field.modulus as a fact in the context"
    · decide +kernel
    · decide +kernel
    · rfl
    · repeat first
        | exact List.forall_mem_nil _
        | refine List.forall_mem_cons.mpr ⟨rfl, ?_⟩
    · accept_parts
    · accept_parts
    · accept_parts
    · accept_effects
    · accept_parts)))

elab "accept_constructor" : tactic => completely do
  evalTactic (← `(tactic| (apply accept_construction; rfl; rfl)))
  repeat
    let inits ← withMainContext do whnf ((← instantiateMVars (← getMainTarget)).getArg! 2)
    if inits.isAppOf ``List.nil then break
    evalTactic (← `(tactic| (apply initializes_cons; case known => accept_value)))
  evalTactic (← `(tactic| exact initializes_nil))
  evalTactic (← `(tactic| (
    apply accept_assertions
    · rfl
    · rfl
    · rfl)))
  repeat
    let actions ← withMainContext do whnf ((← instantiateMVars (← getMainTarget)).getArg! 2)
    if actions.isAppOf ``List.nil then break
    evalTactic (← `(tactic| (
      first | apply Assertions.cons | fail "accept_constructor expects unguarded assertions"
      case known => accept_value
      case good => accept_condition)))
  evalTactic (← `(tactic| exact Assertions.nil))

end Noctium.Verification.Entry
