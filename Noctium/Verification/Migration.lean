import Noctium.Migration

/-! A migration that the compiler accepts never runs on its own result. -/

namespace Noctium.Migration

private theorem bind_ok {α β : Type} {first : Except String α} {next : α → Except String β}
    {result : β} :
    (first >>= next) = .ok result ↔ ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [bind, Except.bind]

@[simp] private theorem pack_ty (ty : Ty) (value : ty.Denote) :
    (Value.pack ty value).ty? = some ty := by
  cases ty with
  | foreign kind => rcases kind with _ | _ | _ <;> rfl
  | jubjubPoint => cases value; rfl
  | _ => rfl

private theorem cast_uint_eval (ctx : EvalContext) (env : EvalEnv) (maximum source result : Nat)
    (inner : Expr (.uint source)) (evaluated : inner.eval ctx env = .ok result) (outcome : Nat)
    (accepted : (Expr.cast (.uint maximum) inner).eval ctx env = .ok outcome) :
    outcome = result := by
  simp only [Expr.eval, evaluated] at accepted
  change (if _ then Except.ok result else _) = Except.ok outcome at accepted
  split at accepted
  · exact (Except.ok.inj accepted).symm
  · contradiction

private theorem literal_type {ty : Ty} (value : Expr ty) (number : Nat)
    (literal : literal? value = some number) : ∃ maximum, ty = .uint maximum := by
  unfold literal? at literal
  split at literal
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · contradiction

private theorem literal_eval (ctx : EvalContext) (env : EvalEnv) {ty : Ty} (value : Expr ty)
    (number : Nat) (literal : literal? value = some number) (result : ty.Denote)
    (evaluated : value.eval ctx env = .ok result) :
    (Value.pack ty result).storedNumber? = some number := by
  fun_induction literal? value generalizing number with
  | case1 =>
    simp only [Option.some.injEq] at literal
    simp only [Expr.eval] at evaluated
    split at evaluated
    · rw [← literal, ← Except.ok.inj evaluated]
      rfl
    · contradiction
  | case2 _ source inner ih =>
    obtain ⟨width, rfl⟩ := literal_type inner number literal
    cases stored : inner.eval ctx env with
    | error message =>
      simp only [Expr.eval, stored] at evaluated
      contradiction
    | ok held =>
      have same := ih number literal held stored
      have equal := cast_uint_eval ctx env _ width held inner stored result evaluated
      subst equal
      exact same
  | case3 => contradiction

private theorem readStored_other (ty other : Ty) (held : Value) (written : held.ty? = some other)
    (different : other ≠ ty) (value : Value) (read : held.readStored ty = .ok value) :
    other.storedAtoms = ty.storedAtoms ∧
      held.storedNumber?.bind (Value.ofStoredNumber? ty) = some value := by
  unfold Value.readStored at read
  simp only [written, different, ite_false] at read
  split at read
  · rename_i atoms
    refine ⟨atoms, ?_⟩
    split at read
    · rename_i found
      rw [found, Except.ok.inj read]
    · contradiction
  · contradiction

private theorem marked_unreadable (ctx : EvalContext) (env : EvalEnv) (prior : PriorCell)
    (next : NextCell) (marked : marks prior next = true) (written : next.ty.Denote)
    (evaluated : next.value.eval ctx env = .ok written) (held : Value)
    (readable : (Value.pack next.ty written).readStored prior.ty = .ok held)
    (value : prior.ty.Denote) :
    (Expr.ref prior.name : Expr prior.ty).eval ctx [(prior.name, held)] ≠ .ok value := by
  obtain ⟨name, priorType, _⟩ := prior
  obtain ⟨_, nextType, expression, _⟩ := next
  simp only [marks, Bool.or_eq_true, bne_iff_ne] at marked
  simp only at written evaluated readable value ⊢
  rcases marked with atoms | above
  · have different : nextType ≠ priorType := fun same => atoms (by rw [same])
    exact absurd (readStored_other _ _ _ (pack_ty _ _) different _ readable).1.symm atoms
  · split at above
    · rename_i maximum _ number priorMaximum _ literal
      have above := of_decide_eq_true above
      have stored := literal_eval ctx env expression number literal written evaluated
      obtain ⟨width, rfl⟩ := literal_type expression number literal
      by_cases same : Ty.uint width = priorType
      · subst same
        simp only [storedMaximum?, Option.some.injEq] at priorMaximum
        subst priorMaximum
        have equal : written = number := Option.some.inj stored
        subst equal
        intro read
        simp only [Value.readStored, Value.pack, Value.ty?, ite_true] at readable
        cases Except.ok.inj readable
        simp only [Expr.eval, List.lookup, beq_self_eq_true, Value.as, ite_true] at read
        rw [canonical_eq] at read
        simp [Nat.not_le.mpr above] at read
        contradiction
      · have converted := (readStored_other _ _ _ (pack_ty _ _) same _ readable).2
        rw [stored, Option.bind_some] at converted
        cases priorType <;> simp only [storedMaximum?, Option.some.injEq, reduceCtorEq]
          at priorMaximum
        all_goals
          subst priorMaximum
          simp [Value.ofStoredNumber?, Nat.not_le.mpr above] at converted
    · contradiction

private theorem readSlots_reads (ctx : EvalContext) :
    ∀ (cells : List PriorCell) (slots : List Value) (env : EvalEnv),
      readSlots ctx cells slots = .ok env → ∀ pair ∈ cells.zip slots,
        ∃ held value, pair.2.readStored pair.1.ty = .ok held ∧
          (Expr.ref pair.1.name : Expr pair.1.ty).eval ctx [(pair.1.name, held)] = .ok value
  | [], _, _, _, pair, member => by simp at member
  | _ :: _, [], _, _, pair, member => by simp at member
  | cell :: cells, slot :: slots, env, accepted, pair, member => by
    simp only [readSlots, bind_ok] at accepted
    obtain ⟨held, read, value, evaluated, rest, others, _⟩ := accepted
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨held, value, read, evaluated⟩
    · exact readSlots_reads ctx cells slots rest others pair member

private theorem written_slots (ctx : EvalContext) (env : EvalEnv) :
    ∀ (prior : List PriorCell) (next : List NextCell) (after : List Value),
      next.mapM (fun cell => do pure (Value.pack cell.ty (← cell.value.eval ctx env))) =
        .ok after → ∀ pair ∈ prior.zip next, ∃ written, pair.2.value.eval ctx env = .ok written ∧
          (pair.1, Value.pack pair.2.ty written) ∈ prior.zip after
  | [], _, _, _, pair, member => by simp at member
  | _ :: _, [], _, _, pair, member => by simp at member
  | cell :: prior, first :: next, after, accepted, pair, member => by
    simp only [List.mapM_cons, bind_ok] at accepted
    obtain ⟨head, ⟨written, evaluated, packed⟩, tail, others, joined⟩ := accepted
    cases Except.ok.inj packed
    cases Except.ok.inj joined
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨written, evaluated, by simp⟩
    · obtain ⟨value, evaluated, found⟩ := written_slots ctx env prior next tail others pair member
      exact ⟨value, evaluated, List.mem_cons_of_mem _ found⟩

/-- `validate_runsOnce` gives the hypothesis for every migration that the compiler accepts. -/
theorem run_twice_fails (ctx : EvalContext) (migration : Migration)
    (once : migration.runsOnce = true) (before after : List Value)
    (first : migration.run ctx before = .ok after) :
    ∃ message, migration.run ctx after = .error message := by
  cases second : migration.run ctx after with
  | error message => exact ⟨message, rfl⟩
  | ok again =>
    simp only [run, bind_ok] at first second
    obtain ⟨env, _, wrote⟩ := first
    obtain ⟨_, read, _⟩ := second
    obtain ⟨⟨prior, next⟩, member, marked⟩ := List.any_eq_true.mp once
    obtain ⟨written, evaluated, stored⟩ := written_slots ctx env _ _ _ wrote _ member
    obtain ⟨held, value, readable, accepted⟩ := readSlots_reads ctx _ _ _ read _ stored
    exact absurd accepted
      (marked_unreadable ctx env prior next marked written evaluated held readable value)

end Noctium.Migration
