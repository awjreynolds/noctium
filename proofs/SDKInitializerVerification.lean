import proofs.SDKInitializerPolicy
import proofs.SDKConstructorInspectVerification

namespace Noctium.SDKInitializerVerification

open SDKConstructorInspectVerification (subject inputs ledger result initial inspect_result no_repeat)

theorem declared : Declared := ⟨rfl, rfl, _, rfl⟩

theorem initialization (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (seed : Nat) :
    evaluate ctx seed = if h : seed ≤ 65535 then
      .ok (ledger ⟨seed, Nat.lt_succ_of_le h⟩ Bool.false)
    else .error "noncanonical value 'seedValue'" := by
  obtain ⟨_, _, span, pinned⟩ := declared
  unfold evaluate
  rw [pinned]
  have policy : 65535 ≤ ScalarPolicy.maxUint := by decide
  by_cases valid : seed ≤ 65535
  · have bound : seed < Field.modulus := Nat.lt_of_le_of_lt valid (by decide)
    with_unfolding_all
      simp! [Expr.eval, Value.as, canonical_eq, policy, valid, bound, modulus, List.foldlM,
        Value.pack, ledger, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · with_unfolding_all
      simp! [Expr.eval, Value.as, canonical_eq, policy, valid, modulus, List.foldlM,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl

theorem accepted (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (seed : Nat) (after : LedgerState) :
    evaluate ctx seed = .ok after ↔
      ∃ n : Fin 65536, seed = n.val ∧ after = ledger n Bool.false := by
  rw [initialization ctx modulus seed]
  constructor
  · split
    · intro success
      exact ⟨_, rfl, (Except.ok.inj success).symm⟩
    · intro impossible
      cases impossible
  · rintro ⟨n, rfl, rfl⟩
    rw [dite_eq_left (Nat.le_of_lt_succ n.isLt)]

theorem rejected (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (seed : Nat) (invalid : 65535 < seed) :
    evaluate ctx seed = .error "noncanonical value 'seedValue'" := by
  rw [initialization ctx modulus seed, dite_eq_right (Nat.not_le_of_lt invalid)]

theorem inspect_once (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (seed : Fin 65536) (after : LedgerState) (success : evaluate ctx seed.val = .ok after) :
    initial after ∧
    subject.entry.run ctx (inputs Bool.true) after = .ok (result seed, ledger seed Bool.true) ∧
    subject.entry.run ctx (inputs Bool.true) (ledger seed Bool.true) =
      .error "state transition guard failed" := by
  obtain ⟨n, same, rfl⟩ := (accepted ctx modulus seed.val after).mp success
  have equal : seed = n := Fin.ext same
  subst n
  have first := inspect_result ctx modulus Bool.true seed Bool.false
  exact ⟨⟨seed, rfl⟩, first, no_repeat ctx modulus Bool.true seed Bool.false _ _ first⟩

theorem functional : Functional := by
  exact ⟨declared, fun ctx modulus =>
    ⟨accepted ctx modulus, rejected ctx modulus, inspect_once ctx modulus⟩⟩

theorem privacy : Privacy := by
  intro ctx modulus left right
  rw [initialization ctx modulus left, initialization ctx modulus right]
  by_cases first : left ≤ 65535 <;> by_cases second : right ≤ 65535 <;>
    simp [release, first, second]
  constructor
  · intro same
    have cells := congrArg LedgerState.cells same
    simpa [ledger] using cells
  · rintro rfl
    rfl

end Noctium.SDKInitializerVerification
