import Noctium.Verification.GenericStateAdmissionPrefix
import Noctium.Verification.LedgerInstructionEffects

namespace Noctium.Verification.LedgerInstructionLowering

open EvaluatedBounds LedgerInstruction LedgerInstructionCells LedgerInstructionLayouts
  LedgerInstructionOperations LedgerInstructionPlacement LedgerInstructionEffects
open Backend Backend.Impact

private theorem extends_same {limit : Nat} {before after changed : Plan}
    (grown : Extends limit before after) (same : changed.operations = after.operations) :
    Extends limit before changed :=
  let ⟨added, shape, placed⟩ := grown
  ⟨added, same.trans shape, placed⟩

private theorem extends_trans {limit : Nat} {first second third : Plan}
    (one : Extends limit first second) (two : Extends limit second third) : Extends limit first third := by
  obtain ⟨left, shape, placed⟩ := one
  obtain ⟨right, more, others⟩ := two
  exact ⟨left ++ right, by rw [more, shape, List.append_assoc], List.forall_mem_append.mpr ⟨placed, others⟩⟩

theorem guarded_extends (state : List StateDecl) (effect : Effect) (guard : Option (Expr .bool))
    (plan : Plan) (small : state.length ≤ 256) :
    Yields (Extends state.length plan) (appendEffectWithActivity state effect guard plan) := by
  unfold appendEffectWithActivity
  extract_lets _ _ _ _ finish
  have finished : ∀ lowered, Yields (Extends state.length plan) (finish lowered) := by
    intro lowered
    refine yields_bind (effect_extends state lowered plan small) fun result grown => ?_
    clear_value finish
    cases guard with
    | none =>
      dsimp only
      split
      · exact yields_pure grown
      · exact yields_pure (extends_same grown rfl)
    | some condition =>
      cases effect <;> first
        | exact yields_pure (extends_same grown rfl)
        | exact yields_throw
        | (dsimp only
           split
           · exact yields_pure (extends_same grown rfl)
           · exact yields_throw)
  clear_value finish
  cases guard with
  | none => exact finished _
  | some condition =>
    cases effect <;> first
      | exact finished _
      | exact yields_throw
      | (dsimp only; split <;> first | exact finished _ | exact yields_throw)

theorem trace_extends {state : List StateDecl} {guards : List (Option (Expr .bool))}
    {items : List (Effect × Nat)} {before after : Plan} {offsets : List Nat}
    (small : state.length ≤ 256)
    (trace : GuardedEffectTrace state guards items before after offsets) :
    Extends state.length before after := by
  induction trace with
  | nil plan => exact ⟨[], (List.append_nil _).symm, List.forall_mem_nil _⟩
  | cons step _ ih => exact extends_trans (guarded_extends _ _ _ _ small _ step) ih

private theorem yields_fold {items : List α} {good : β → Prop} {step : β → α → Except ε β}
    (keep : ∀ current item, good current → Yields good (step current item)) {start : β}
    (first : good start) : Yields good (items.foldlM step start) := by
  induction items generalizing start with
  | nil => exact yields_pure first
  | cons item items ih =>
    rw [List.foldlM_cons]
    exact yields_bind (keep start item first) fun next holds => ih holds

private theorem yields_loop {items : List α} {good : β → Prop} {step : α → β → β}
    (keep : ∀ item current, good current → good (step item current)) {start : β} (first : good start) :
    Yields good (forIn items start fun item current => pure (.yield (step item current)) : Except ε β) := by
  rw [List.forIn_pure_yield_eq_foldl]
  refine yields_pure ?_
  induction items generalizing start with
  | nil => exact first
  | cons item items ih => exact ih (keep item start first)

private theorem pair_extends {limit : Nat} {before current : Plan} {value : Aligned}
    (grown : Extends limit before current) {changed : Plan}
    (same : changed.operations = current.operations ++ [.push value, .popeq value]) (narrow : Narrow value) :
    Extends limit before changed :=
  extends_trans grown ⟨_, same, List.forall_mem_cons.mpr
    ⟨free rfl rfl (List.forall_mem_singleton.mpr narrow), List.forall_mem_singleton.mpr
      (free rfl rfl (List.forall_mem_singleton.mpr narrow))⟩⟩

theorem inputs_extend (limit : Nat) (inputs : List Input) (plan : Plan) :
    Yields (Extends limit plan) (publicInputPlan inputs plan) := by
  have start : Extends limit plan plan := ⟨[], (List.append_nil _).symm, List.forall_mem_nil _⟩
  refine yields_fold (fun current input grown => ?_) start
  obtain ⟨name, ty, visibility, span⟩ := input
  cases visibility with
  | «private» => exact yields_pure grown
  | «public» =>
    cases ty with
    | bytes length =>
      iterate 33 (
        obtain _ | length := length
        · first
          | exact yields_pure (pair_extends grown rfl trivial)
          | exact yields_pure grown)
      exact yields_pure (pair_extends grown rfl trivial)
    | «foreign» kind =>
      refine yields_bind (yields_loop (fun index current grown => ?_) grown) fun _ grown => yields_pure grown
      exact pair_extends grown rfl trivial
    | jubjubPoint =>
      refine yields_bind (yields_loop (fun index current grown => ?_) grown) fun _ grown => yields_pure grown
      exact pair_extends grown rfl trivial
    | _ => exact yields_pure (pair_extends grown rfl trivial)

theorem lower_positioned {state : List StateDecl} {entry : Entrypoint} {plan : Plan}
    (small : state.length ≤ 256) (lowered : lower state entry = .ok plan) :
    ∀ op ∈ plan.operations, Positioned state.length op := by
  obtain ⟨_, inputPlan, _, inputs, trace⟩ :=
    GenericStateAdmissionPrefix.lower_guarded_effect_trace state entry plan lowered
  obtain ⟨added, shape, placed⟩ := extends_trans
    (inputs_extend state.length entry.circuit.inputs {} inputPlan inputs) (trace_extends small trace)
  rw [shape]
  exact placed

theorem plan_groups_decode {ctx : EvalContext} {env : EvalEnv} (modulus : ctx.modulus = Field.modulus)
    {plan : Plan} (checked : plan.checkOperands = .ok ())
    (positioned : ∀ op ∈ plan.operations, Positioned 256 op)
    (bounded : ∀ op ∈ plan.operations, Bounded op) {group : List Scalar}
    (inside : group ∈ plan.fieldGroups) {words : List Nat}
    (evaluated : group.mapM (·.eval ctx env) = .ok words) :
    ∃ value, ∀ tail, instruction (words ++ tail) = some (value, tail) := by
  have present := Plan.groups_nonempty checked group inside
  obtain ⟨op, member, inside⟩ := List.mem_flatMap.mp inside
  exact operation_decodes modulus op (placed_of (positioned op member) (bounded op member)) group inside
    present words evaluated

theorem flat_root_groups_decode {ctx : EvalContext} {env : EvalEnv}
    (modulus : ctx.modulus = Field.modulus) {state : List StateDecl} {entry : Entrypoint} {plan : Plan}
    (flat : state.length ≤ rootSegmentLength) (lowered : lowerLedger state entry = .ok plan)
    (bounded : ∀ op ∈ plan.operations, Bounded op) {group : List Scalar}
    (inside : group ∈ plan.fieldGroups) {words : List Nat}
    (evaluated : group.mapM (·.eval ctx env) = .ok words) :
    ∃ value, ∀ tail, instruction (words ++ tail) = some (value, tail) := by
  have limit : state.length ≤ 256 := Nat.le_trans flat (by decide)
  have logical := lowerLedger_flat flat entry ▸ lowered
  exact plan_groups_decode modulus (lowerLedger_operands lowered)
    (fun op member => let ⟨slot, height, narrow⟩ := lower_positioned limit logical op member
      ⟨fun number inside => Nat.lt_of_lt_of_le (slot number inside) limit, height, narrow⟩)
    bounded inside evaluated

end Noctium.Verification.LedgerInstructionLowering
