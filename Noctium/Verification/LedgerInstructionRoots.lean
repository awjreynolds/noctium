import Noctium.Verification.LedgerInstructionLowering

namespace Noctium.Verification.LedgerInstructionRoots

open EvaluatedBounds LedgerInstruction LedgerInstructionCells LedgerInstructionLayouts
  LedgerInstructionOperations LedgerInstructionPlacement LedgerInstructionEffects
  LedgerInstructionLowering
open Backend Backend.Impact

private theorem path_small {total slot : Nat} (small : slot < 256) :
    ∀ step ∈ rootPath total slot, step < 256 := by
  fun_induction rootPath total slot
  case case1 => exact List.forall_mem_singleton.mpr small
  case case2 total slot large remainder first segment index found ih =>
    simp only [rootSegmentLength] at found ih ⊢
    split at found <;> cases found <;>
      exact List.forall_mem_append.mpr
        ⟨ih (by omega), List.forall_mem_singleton.mpr (by omega)⟩

private theorem steps_narrow {steps : List Nat} (small : ∀ step ∈ steps, step < 256)
    {keys : List Aligned} (narrow : ∀ key ∈ keys, Narrow key) :
    ∀ key ∈ steps.map slotKey ++ keys, Narrow key :=
  List.forall_mem_append.mpr ⟨fun key inside => by
    obtain ⟨step, member, rfl⟩ := List.mem_map.mp inside
    exact slot_literal (small step member), narrow⟩

private theorem placed_key {total slot : Nat} {keys : List Aligned} {found : Nat × List Aligned}
    (small : slot < 256) (narrow : ∀ key ∈ keys, Narrow key)
    (same : (do
      let first :: rest := rootPath total slot | throw "a root path has no key"
      let keys := rest.map slotKey ++ keys
      if keys.length > 12 then
        throw s!"a state path in a root with {total} fields has {keys.length + 1} keys; \
          the limit is {12 + 1}"
      pure (first, keys) : Except String (Nat × List Aligned)) = .ok found) :
    found.1 < 256 ∧ ∀ key ∈ found.2, Narrow key := by
  have small := path_small (total := total) small
  split at same
  · next first rest path =>
    replace same := guard_ok same
    cases Except.ok.inj same
    rw [path] at small
    exact ⟨small first (by simp), steps_narrow (fun step inside => small step (by simp [inside])) narrow⟩
  · cases same

private theorem root_key_positioned {total slot : Nat} (small : slot < 256) {position : List Op}
    (same : (do
      let first :: rest := rootPath total slot | throw "a root path has no key"
      let some final := rest.getLast? | throw "a nested root path has one key"
      pure [.indexPath first true (rest.dropLast.map slotKey), .push (slotKey final)] :
        Except String (List Op)) = .ok position) : ∀ op ∈ position, Positioned 256 op := by
  have small := path_small (total := total) small
  split at same
  · next first rest path =>
    rw [path] at small
    have ⟨head, tail⟩ := List.forall_mem_cons.mp small
    split at same
    · next final last =>
      cases Except.ok.inj same
      have thin := steps_narrow (fun step inside => tail step (List.dropLast_subset _ inside))
        (List.forall_mem_nil _)
      rw [List.append_nil] at thin
      exact List.forall_mem_cons.mpr
        ⟨⟨List.forall_mem_singleton.mpr head, List.forall_mem_nil _, thin⟩,
          List.forall_mem_singleton.mpr ⟨List.forall_mem_nil _, List.forall_mem_nil _,
            List.forall_mem_singleton.mpr (slot_literal (tail final (List.mem_of_getLast? last)))⟩⟩
    · cases same
  · cases same

theorem nested_positioned {total : Nat} {plan nested : Plan} (large : rootSegmentLength < total)
    (ok : plan.nestRoot total = .ok nested)
    (positioned : ∀ op ∈ plan.operations, Positioned 256 op) :
    ∀ op ∈ nested.operations, Positioned 256 op := by
  refine Plan.nestRoot_all ok large (fun op member next same => ?_) (fun slot member position same => ?_)
  · have ⟨slot, height, narrow⟩ := positioned op member
    clear positioned member
    cases op
    all_goals first
      | (cases Except.ok.inj same
         exact ⟨List.forall_mem_nil _, List.forall_mem_nil _, narrow⟩)
      | (obtain ⟨⟨first, keys⟩, found, same⟩ := bind_ok.mp same
         cases Except.ok.inj same
         have ⟨small, thin⟩ := placed_key (slot _ (List.mem_singleton.mpr rfl)) narrow found
         exact ⟨List.forall_mem_singleton.mpr small, height, thin⟩)
      | (replace same := guard_ok same
         cases Except.ok.inj same
         exact ⟨List.forall_mem_nil _, List.forall_mem_nil _, List.forall_mem_nil _⟩)
      | (obtain ⟨⟨first, keys⟩, found, same⟩ := bind_ok.mp same
         cases Except.ok.inj same
         have ⟨head, rest⟩ := List.forall_mem_cons.mp narrow
         have ⟨small, thin⟩ := placed_key (slot _ (List.mem_singleton.mpr rfl)) rest found
         exact ⟨List.forall_mem_singleton.mpr small, height, List.forall_mem_cons.mpr ⟨head, thin⟩⟩)
  · have small : slot < 256 :=
      ((positioned _ member).2.2 _ (List.mem_singleton.mpr rfl)).2 slot rfl
    exact root_key_positioned small same

theorem nested_groups_decode {ctx : EvalContext} {env : EvalEnv}
    (modulus : ctx.modulus = Field.modulus) {state : List StateDecl} {entry : Entrypoint} {plan : Plan}
    (limit : state.length ≤ 256) (lowered : lowerLedger state entry = .ok plan)
    (bounded : ∀ op ∈ plan.operations, Bounded op) {group : List Scalar}
    (inside : group ∈ plan.fieldGroups) {words : List Nat}
    (evaluated : group.mapM (·.eval ctx env) = .ok words) :
    ∃ value, ∀ tail, instruction (words ++ tail) = some (value, tail) := by
  by_cases flat : state.length ≤ rootSegmentLength
  · exact flat_root_groups_decode modulus flat lowered bounded inside evaluated
  · obtain ⟨base, logical, accepted⟩ := (lowerLedger_ok _ _ _).mp lowered
    refine plan_groups_decode modulus (lowerLedger_operands lowered) ?_ bounded inside evaluated
    have nested : base.nestRoot state.length = .ok plan := by
      unfold nestPlan at accepted
      cases found : base.nestRoot state.length with
      | error _ => simp [found, Except.mapError] at accepted
      | ok result => rw [found] at accepted; cases accepted; rfl
    exact nested_positioned (Nat.lt_of_not_le flat) nested fun op member =>
      let ⟨slot, height, narrow⟩ := lower_positioned limit logical op member
      ⟨fun number inside => Nat.lt_of_lt_of_le (slot number inside) limit, height, narrow⟩

end Noctium.Verification.LedgerInstructionRoots
