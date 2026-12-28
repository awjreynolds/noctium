import Noctium.Verification.LedgerInstructionLowering
import Noctium.Verification.LedgerInstructionMatches

namespace Noctium.Verification.LedgerInstructionRoots

open EvaluatedBounds LedgerInstruction LedgerInstructionCells LedgerInstructionLayouts
  LedgerInstructionOperations LedgerInstructionPlacement LedgerInstructionEffects
  LedgerInstructionLowering LedgerInstructionMatches LedgerInstructionMeaning LedgerInstructionValue
open Backend Backend.Impact

private abbrev Reached (total slot : Nat) : Prop := slot < total ∨ slot < 256

private theorem path_small {total slot : Nat} (reached : Reached total slot) :
    ∀ step ∈ rootPath total slot, step < 256 := by
  fun_induction rootPath total slot
  case case1 total slot flat =>
    simp only [rootSegmentLength] at flat
    exact List.forall_mem_singleton.mpr (by omega)
  case case2 total slot large remainder first segment index found ih =>
    have width : (total - first) % 15 = 0 ∧ 0 < first ∧ first ≤ 15 := by
      simp only [rootSegmentLength] at large
      by_cases zero : total % 15 = 0
      · have whole : first = 15 := dite_eq_left_of_eq_true (eq_true zero)
        omega
      · have part : first = total % 15 := dite_eq_right_of_eq_false (eq_false zero)
        omega
    simp only [rootSegmentLength] at found ih large ⊢
    split at found <;> cases found <;>
      exact List.forall_mem_append.mpr
        ⟨ih (by change _ < (total + 14) / 15 ∨ _; omega), List.forall_mem_singleton.mpr (by omega)⟩

private theorem steps_narrow {steps : List Nat} (small : ∀ step ∈ steps, step < 256)
    {keys : List Aligned} (narrow : ∀ key ∈ keys, Narrow key) :
    ∀ key ∈ steps.map slotKey ++ keys, Narrow key :=
  List.forall_mem_append.mpr ⟨fun key inside => by
    obtain ⟨step, member, rfl⟩ := List.mem_map.mp inside
    exact slot_literal (small step member), narrow⟩

private theorem placed_key {total slot : Nat} {keys : List Aligned} {found : Nat × List Aligned}
    (reached : Reached total slot) (narrow : ∀ key ∈ keys, Narrow key)
    (same : (do
      let first :: rest := rootPath total slot | throw "a root path has no key"
      let keys := rest.map slotKey ++ keys
      if keys.length > 12 then
        throw s!"a state path in a root with {total} fields has {keys.length + 1} keys; \
          the limit is {12 + 1}"
      pure (first, keys) : Except String (Nat × List Aligned)) = .ok found) :
    found.1 < 256 ∧ ∀ key ∈ found.2, Narrow key := by
  have small := path_small reached
  split at same
  · next first rest path =>
    replace same := guard_ok same
    cases Except.ok.inj same
    rw [path] at small
    exact ⟨small first (by simp), steps_narrow (fun step inside => small step (by simp [inside])) narrow⟩
  · cases same

private theorem root_key_positioned {total slot : Nat} (reached : Reached total slot) {position : List Op}
    (same : (do
      let first :: rest := rootPath total slot | throw "a root path has no key"
      let some final := rest.getLast? | throw "a nested root path has one key"
      pure [.indexPath first true (rest.dropLast.map slotKey), .push (slotKey final)] :
        Except String (List Op)) = .ok position) : ∀ op ∈ position, Positioned 256 op := by
  have small := path_small reached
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

private theorem nested_positioned {total : Nat} {plan nested : Plan} (large : rootSegmentLength < total)
    (ok : plan.nestRoot total = .ok nested) (laid : Laid total plan.operations) :
    ∀ op ∈ nested.operations, Positioned 256 op := by
  refine Plan.nestRoot_all ok large laid (free rfl rfl (List.forall_mem_nil _))
    (free rfl rfl (List.forall_mem_nil _)) (fun op positioned next same => ?_)
    (fun slot named position same => ?_)
  · have ⟨slot, height, narrow⟩ := positioned
    clear positioned
    cases op
    all_goals first
      | (cases Except.ok.inj same
         exact ⟨List.forall_mem_nil _, List.forall_mem_nil _, narrow⟩)
      | (obtain ⟨⟨first, keys⟩, found, same⟩ := bind_ok.mp same
         cases Except.ok.inj same
         have ⟨small, thin⟩ := placed_key (.inl (slot _ (List.mem_singleton.mpr rfl))) narrow found
         exact ⟨List.forall_mem_singleton.mpr small, height, thin⟩)
      | (replace same := guard_ok same
         cases Except.ok.inj same
         exact ⟨List.forall_mem_nil _, List.forall_mem_nil _, List.forall_mem_nil _⟩)
      | (obtain ⟨⟨first, keys⟩, found, same⟩ := bind_ok.mp same
         cases Except.ok.inj same
         have ⟨head, rest⟩ := List.forall_mem_cons.mp narrow
         have ⟨small, thin⟩ := placed_key (.inl (slot _ (List.mem_singleton.mpr rfl))) rest found
         exact ⟨List.forall_mem_singleton.mpr small, height, List.forall_mem_cons.mpr ⟨head, thin⟩⟩)
  · refine root_key_positioned (named.imp_right fun positioned => ?_) same
    exact (positioned.2.2 _ (List.mem_singleton.mpr rfl)).2 slot rfl

private theorem flat_positioned {limit : Nat} (small : limit ≤ 256) {operations : List Op}
    (laid : Laid limit operations) : ∀ op ∈ operations, Positioned 256 op := by
  have key {slot : Nat} (below : slot < limit) : Positioned 256 (.push (slotKey slot)) :=
    free rfl rfl (List.forall_mem_singleton.mpr (slot_literal (Nat.lt_of_lt_of_le below small)))
  have wide {op : Op} (positioned : Positioned limit op) : Positioned 256 op :=
    ⟨fun slot inside => Nat.lt_of_lt_of_le (positioned.1 slot inside) small, positioned.2⟩
  have plain {op : Op} (noSlot : slots op = []) (noHeight : heights op = []) (noCell : op.cells = []) :
      Positioned 256 op := free noSlot noHeight (noCell ▸ List.forall_mem_nil _)
  induction laid with
  | nil => exact List.forall_mem_nil _
  | one fits _ ih => exact List.forall_mem_cons.mpr ⟨wide fits, ih⟩
  | write below fits _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨key below, List.forall_mem_cons.mpr ⟨wide fits,
      List.forall_mem_cons.mpr ⟨plain rfl rfl rfl, ih⟩⟩⟩
  | empty below fits _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨key below, List.forall_mem_cons.mpr ⟨wide fits,
      List.forall_mem_cons.mpr ⟨plain rfl rfl rfl, List.forall_mem_cons.mpr ⟨plain rfl rfl rfl, ih⟩⟩⟩⟩

theorem lowered_placed {state : List StateDecl} {entry : Entrypoint} {plan : Plan}
    (lowered : lowerLedger state entry = .ok plan) : ∀ op ∈ plan.operations, Placed op := by
  have positioned : ∀ op ∈ plan.operations, Positioned 256 op := by
    by_cases flat : state.length ≤ rootSegmentLength
    · exact flat_positioned (Nat.le_trans flat (by decide))
        (lower_laid (lowerLedger_flat flat entry ▸ lowered))
    · obtain ⟨base, logical, accepted⟩ := (lowerLedger_ok _ _ _).mp lowered
      have nested : base.nestRoot state.length = .ok plan := by
        unfold nestPlan at accepted
        cases found : base.nestRoot state.length with
        | error _ => simp [found, Except.mapError] at accepted
        | ok result => rw [found] at accepted; cases accepted; rfl
      exact nested_positioned (Nat.lt_of_not_le flat) nested (lower_laid logical)
  exact fun op member => placed_of (positioned op member)
    (bounded_of (Plan.sizes_fit (lowerLedger_operands lowered) op member))

theorem lowered_groups_decode {ctx : EvalContext} {env : EvalEnv}
    (modulus : ctx.modulus = Field.modulus) {state : List StateDecl} {entry : Entrypoint} {plan : Plan}
    (lowered : lowerLedger state entry = .ok plan) {group : List Scalar}
    (inside : group ∈ plan.fieldGroups) {words : List Nat}
    (evaluated : group.mapM (·.eval ctx env) = .ok words) :
    ∃ value, ∀ tail, instruction (words ++ tail) = some (value, tail) := by
  have present := Plan.groups_nonempty (lowerLedger_operands lowered) group inside
  obtain ⟨op, member, inside⟩ := List.mem_flatMap.mp inside
  exact operation_decodes modulus op (lowered_placed lowered op member) group inside present words
    evaluated

def ReadsAsMeant (ctx : EvalContext) (env : EvalEnv) (group : List Scalar) (meaning : Meaning) : Prop :=
  ∀ words, group.mapM (·.eval ctx env) = .ok words →
    ∃ value, valueOf (·.eval ctx env) meaning = .ok value ∧
      ∀ tail, instruction (words ++ tail) = some (value, tail)

private theorem paired_flat {related : α → β → Prop} {items : List γ} {first : γ → List α}
    {second : γ → List β} (each : ∀ item ∈ items, Paired related (first item) (second item)) :
    Paired related (items.flatMap first) (items.flatMap second) := by
  induction items with
  | nil => exact .nil
  | cons item items ih =>
    exact (each item (List.mem_cons_self ..)).append
      (ih fun other inside => each other (List.mem_cons_of_mem _ inside))

private theorem paired_with {related other : α → β → Prop} {first : List α} {second : List β}
    (pairs : Paired related first second) (step : ∀ item ∈ first, ∀ partner, related item partner → other item partner) :
    Paired other first second := by
  induction pairs with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons (step _ (List.mem_cons_self ..) _ head)
      (ih fun item inside => step item (List.mem_cons_of_mem _ inside))

theorem lowered_groups_mean {ctx : EvalContext} {env : EvalEnv}
    (modulus : ctx.modulus = Field.modulus) {state : List StateDecl} {entry : Entrypoint} {plan : Plan}
    (lowered : lowerLedger state entry = .ok plan) :
    Paired (ReadsAsMeant ctx env) plan.fieldGroups (plan.operations.flatMap meaning) := by
  have pairs : Paired (Match ctx env) plan.fieldGroups (plan.operations.flatMap meaning) :=
    paired_flat fun op member => operation_matches modulus op (lowered_placed lowered op member)
  refine paired_with pairs fun group inside meaning matched words evaluated => ?_
  have ⟨settled, shaped⟩ := matched (Plan.groups_nonempty (lowerLedger_operands lowered) group inside)
  obtain ⟨value, read⟩ := lowered_groups_decode modulus lowered inside evaluated
  exact ⟨value, reads_as_meant modulus shaped (settled words evaluated) read, read⟩

end Noctium.Verification.LedgerInstructionRoots
