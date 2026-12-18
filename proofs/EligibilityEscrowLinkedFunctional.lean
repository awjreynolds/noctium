import proofs.EligibilityEscrowPairHistory

namespace Noctium.EligibilityEscrowLinkedFunctional

open Verification NativeRelation EligibilityEscrowPair EligibilityEscrowAuthenticated
open EligibilityEscrowCompositionProof (attempt observedCredit vault vault_cannot_run_alone)

/-- A funded four-cell vault and its registry are interpreted through the
canonical state constructors in `State.before`. The agreement concerns the
two hash calls and the unpaged source context. Child identification and
atomicity are the modeled host boundary. -/
structure Scope (ctx : EvalContext) (h : Hash) (q : Request) (s : State) : Prop where
  agreement : Agreement ctx h q
  positive : 0 < s.locked.val
  fundedWidth : s.locked.val < 2 ^ 64

/-- This specification refers to the request, the two starting states and
the supplied child. It asks for no successful run or satisfying witness. -/
def Enabled (h : Hash) (q : Request) (s : State) (child : Child) : Prop :=
  Eligible h q s ∧ child = linkedChild s q h

/-- The linked host runs the actual registry operation and the vault prefix
and payout around its authenticated claim. Refusal retains both owners. -/
def Run (ctx : EvalContext) (q : Request) (s : State) (child : Child) :
    _root_.Bool × Owners :=
  attempt (submit ctx q child) s.before

/-- The registry is spent, both immutable registration fields and the vault's
registry pointer remain intact, and the registered recipient receives the
entire funded balance. Owner layout equality follows from `publicPayout`. -/
def Postcondition (s : State) (after : Owners) : Prop :=
  after = publicPayout s ∧ observedUsed after.1 = some Bool.true ∧
  observedLocked after.2 = some 0 ∧ observedCredit after.2 = some s.locked.val ∧
  observedPayee after.2 = some s.registered.val ∧
  escrowAllocation after.2 = escrowAllocation s.before.2

open scoped Classical in
theorem run_exact {ctx : EvalContext} {h : Hash} {q : Request} {s : State}
    (artifacts : Artifacts) (scope : Scope ctx h q s) (child : Child) :
    Run ctx q s child =
      if Enabled h q s child then (Bool.true, s.after q) else (Bool.false, s.before) := by
  unfold Run Enabled
  rw [funded_iff artifacts scope.agreement s scope.positive scope.fundedWidth child,
    verified_iff artifacts h q s]
  by_cases enabled : Eligible h q s ∧ child = linkedChild s q h
  · simp only [ite_eq_left enabled]
  · simp only [ite_eq_right enabled]

theorem progress {ctx : EvalContext} {h : Hash} {q : Request} {s : State} {child : Child}
    (artifacts : Artifacts) (scope : Scope ctx h q s) (enabled : Enabled h q s child) :
    Run ctx q s child = (Bool.true, s.after q) := by
  rw [run_exact artifacts scope child, ite_eq_left enabled]

theorem success_iff {ctx : EvalContext} {h : Hash} {q : Request} {s : State} {child : Child}
    (artifacts : Artifacts) (scope : Scope ctx h q s) (after : Owners) :
    Run ctx q s child = (Bool.true, after) ↔
      Enabled h q s child ∧ after = s.after q := by
  rw [run_exact artifacts scope child]
  by_cases enabled : Enabled h q s child
  · rw [ite_eq_left enabled]
    exact ⟨fun equal => ⟨enabled, (congrArg Prod.snd equal).symm⟩,
      fun ⟨_, equal⟩ => by rw [equal]⟩
  · rw [ite_eq_right enabled]
    exact ⟨fun equal => (Bool.false_ne_true (congrArg Prod.fst equal)).elim,
      fun result => (enabled result.1).elim⟩

theorem preservation {ctx : EvalContext} {h : Hash} {q : Request} {s : State} {child : Child}
    (artifacts : Artifacts) (scope : Scope ctx h q s) {after : Owners}
    (committed : Run ctx q s child = (Bool.true, after)) :
    Enabled h q s child ∧ Postcondition s after := by
  obtain ⟨enabled, rfl⟩ := (success_iff artifacts scope after).mp committed
  have registered := enabled.1.2.1
  have exactState : s.after q = publicPayout s := by
    simp only [State.after, publicPayout, registered]
  refine ⟨enabled, ?_⟩
  rw [exactState]
  simp [Postcondition, publicPayout, State.before, observedUsed, observedLocked, observedCredit,
    observedPayee, escrowAllocation, registryStateFor, vaultStateFor, vaultStateAfterFor, List.lookup_cons]

theorem refusal {ctx : EvalContext} {h : Hash} {q : Request} {s : State} {child : Child}
    (artifacts : Artifacts) (scope : Scope ctx h q s) (disabled : ¬ Enabled h q s child) :
    Run ctx q s child = (Bool.false, s.before) := by
  rw [run_exact artifacts scope child, ite_eq_right disabled]

/-- Retry from the actual returned owners. No agreement or authorization
premise is needed for the retry once the first call spends the registry. -/
theorem replay_refused {ctx : EvalContext} {h : Hash} {q : Request} {s : State} {child : Child}
    (artifacts : Artifacts) (scope : Scope ctx h q s) {after : Owners}
    (committed : Run ctx q s child = (Bool.true, after)) (retry : Request) (supplied : Child) :
    attempt (submit ctx retry supplied) after = (Bool.false, after) := by
  have fixed := (preservation artifacts scope committed).2.1
  subst after
  have suffix := spent_suffix scope.agreement.registryHash.modulus s (publicPayout s).2 [(retry, supplied)]
  change executeAll ctx [(retry, supplied)] (publicPayout s) = ([], publicPayout s) at suffix
  cases ran : attempt (submit ctx retry supplied) (publicPayout s) with
  | mk decision owners =>
    cases decision <;> simp [executeAll, ran] at suffix ⊢
    exact suffix

private def fixtureHash : Hash := fun words => scalar ((words.map Fin.val).sum)

private def fixtureContext : EvalContext :=
  { modulus := Field.modulus
    poseidon2 := fun d c b => .ok (scalar (d + c + b)).val
    transientHash := fun words => .ok (scalar words.sum).val }

private def fixtureState : State :=
  ⟨⟨List.replicate 32 0, by simp, by simp⟩, scalar 7, scalar 33, Bool.false, scalar 42,
    .cell (NativeState.field zero)⟩

private def fixtureRequest : Request := ⟨scalar 11, scalar 7, scalar 33, scalar 9⟩

private theorem fixture_scope : Scope fixtureContext fixtureHash fixtureRequest fixtureState :=
  ⟨⟨⟨rfl, fun d c b => by simp [fixtureContext, fixtureHash, Nat.add_comm, Nat.add_left_comm]⟩,
    rfl, rfl, rfl⟩, by decide, by decide⟩

/-- The fixture exercises the linked source evaluator, with 42 units and an
unused registration. The oracle is a deterministic field-sum test double. -/
theorem funded_witness (artifacts : Artifacts) :
    ∃ ctx h q s child, Scope ctx h q s ∧ Enabled h q s child ∧
      Run ctx q s child = (Bool.true, s.after q) ∧
      Postcondition s (s.after q) ∧ observedCredit (s.after q).2 = some 42 := by
  let child := linkedChild fixtureState fixtureRequest fixtureHash
  have enabled : Enabled fixtureHash fixtureRequest fixtureState child :=
    ⟨⟨rfl, rfl, rfl, rfl, by decide, by decide⟩, rfl⟩
  have committed := progress artifacts fixture_scope enabled
  exact ⟨fixtureContext, fixtureHash, fixtureRequest, fixtureState, child,
    fixture_scope, enabled, committed, (preservation artifacts fixture_scope committed).2, rfl⟩

/-- The same eligible request pays with the linked child and preserves both
owners with a changed child commitment. Eligibility alone cannot authorize
an independently supplied child. -/
theorem changed_child_control (artifacts : Artifacts) :
    let child := linkedChild fixtureState fixtureRequest fixtureHash
    Run fixtureContext fixtureRequest fixtureState child =
      (Bool.true, fixtureState.after fixtureRequest) ∧
    Run fixtureContext fixtureRequest fixtureState {child with commitment := 52} =
      (Bool.false, fixtureState.before) := by
  let child := linkedChild fixtureState fixtureRequest fixtureHash
  have eligible : Eligible fixtureHash fixtureRequest fixtureState :=
    ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩
  refine ⟨progress artifacts fixture_scope ⟨eligible, rfl⟩, refusal artifacts fixture_scope ?_⟩
  intro changed
  have commitment := congrArg Child.commitment changed.2
  exact (by decide : (52 : Nat) ≠ 51) commitment

/-- The selected vault entrypoint has no accepted execution in
`Entrypoint.run`. Its linked functional evidence uses `Run` above. -/
theorem standalone_progress_impossible (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    ¬ ∃ result, vault.run ctx env state = .ok result := by
  rintro ⟨result, success⟩
  exact vault_cannot_run_alone ctx env state result success

/-- The linked functional obligation belongs to this evaluator, not the
single-entrypoint policy registry. The artifact premises are the checked
registry and vault pair. Deployed identity and real host atomicity require
separate evidence. -/
structure FunctionalObligation (artifacts : Artifacts) : Prop where
  progress : ∀ ctx h q s child, Scope ctx h q s → Enabled h q s child →
    Run ctx q s child = (Bool.true, s.after q)
  preservation : ∀ ctx h q s child after, Scope ctx h q s →
    Run ctx q s child = (Bool.true, after) → Enabled h q s child ∧ Postcondition s after
  refusal : ∀ ctx h q s child, Scope ctx h q s → ¬ Enabled h q s child →
    Run ctx q s child = (Bool.false, s.before)
  replay : ∀ ctx h q s child after, Scope ctx h q s → Run ctx q s child = (Bool.true, after) →
    ∀ retry supplied, attempt (submit ctx retry supplied) after = (Bool.false, after)
  nonvacuity : ∃ ctx h q s child, Scope ctx h q s ∧ Enabled h q s child ∧
    Run ctx q s child = (Bool.true, s.after q) ∧ Postcondition s (s.after q)

theorem functional (artifacts : Artifacts) : FunctionalObligation artifacts := by
  refine ⟨fun _ _ _ _ _ => progress artifacts, fun _ _ _ _ _ _ scope committed => preservation artifacts scope committed,
    fun _ _ _ _ _ => refusal artifacts, fun _ _ _ _ _ _ scope committed => replay_refused artifacts scope committed, ?_⟩
  obtain ⟨ctx, h, q, s, child, scope, enabled, executed, post, _⟩ := funded_witness artifacts
  exact ⟨ctx, h, q, s, child, scope, enabled, executed, post⟩

end Noctium.EligibilityEscrowLinkedFunctional
