import Noctium.Verification.EntryAccept

namespace Noctium.Verification.Entry

syntax "accept_fits" : tactic
syntax "accept_lookup" : tactic
syntax "accept_value" : tactic
syntax "accept_condition" : tactic
syntax "accept_effect" : tactic
syntax "accept_effects" : tactic
syntax "accept_parts" : tactic

macro_rules
  | `(tactic| accept_fits) => `(tactic| first
    | rfl
    | assumption
    | (simp only [entry_fact, Nat.reduceLeDiff]; first | done | assumption | omega)
    | fail "accept_entry needs the range of this value as a fact in the context")

macro_rules
  | `(tactic| accept_lookup) => `(tactic| first
    | assumption
    | (simp only [entry_fact, ↓reduceIte, String.reduceEq]; first | done | assumption | rfl)
    | fail "accept_entry needs this stored value as a fact in the context")

macro_rules
  | `(tactic| accept_condition) => `(tactic| first
    | rfl
    | assumption
    | (simp [*]; done)
    | fail "accept_entry needs this assert as a fact in the context")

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
      | ``Expr.boolOr => `(tactic| (apply known_boolOr <;> accept_value))
      | ``Expr.boolXor => `(tactic| (apply known_boolXor <;> accept_value))
      | ``Expr.select => `(tactic| (
        apply known_key
        · first | rfl | assumption
        · accept_value
        · accept_value
        · accept_fits
        · accept_fits))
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
    unless call.isAppOfArity ``runEffectsWithGuardsAndEnv 5 do
      throwError "accept_entry expects one effect"
    let effect ← whnf ((← whnf (call.getArg! 1)).getArg! 1)
    let guard_ ← whnf ((← whnf (call.getArg! 2)).getArg! 1)
    let some head := effect.getAppFn.constName? | throwError "no normal form of {effect}"
    let script ← match head, guard_.isAppOf ``Option.none with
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
  evalTactic (← `(tactic| first
    | rfl
    | fail "accept_constructor covers a constructor that only initializes cells"))

end Noctium.Verification.Entry
