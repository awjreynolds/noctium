import proofs.SDKPairWitnessPolicy

/-! Evaluate the actual elaborated witness circuit and PairWitness entrypoint.
The sibling PairCallArguments shares the circuit but changes the call ABI. -/
namespace Noctium.SDKPairWitnessVerification

open Verification

theorem source_layout :
    subject.contract.name = "TypedWitness.PairWitness" ∧ subject.entry.name = "claim" ∧
    subject.entry.circuit = TypedWitness.pairRelation ∧
    subject.entry.callInputs = [] ∧ subject.entry.returns = [] ∧
    subject.entry.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) =
      [("expected", .uint 255, .«public»), ("request.amount", .native, .«private»),
       ("request.okay", .native, .«private»), ("$helper7", .native, .«private»),
       ("$helper8", .native, .«private»)] ∧
    subject.entry.circuit.privateOrigins = [("$helper7", .provider), ("$helper8", .provider)] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem byte (x : Fin 256) : x.val ≤ 255 := Nat.le_of_lt_succ x.isLt
private theorem below (x : Fin 256) : x.val < Field.modulus :=
  Nat.lt_trans x.isLt (by decide)
private theorem flag (b : _root_.Bool) : b.toNat ≤ 1 := by cases b <;> decide
private theorem flagBelow (b : _root_.Bool) : b.toNat < Field.modulus := by cases b <;> decide

private theorem small (x : Fin 256) : ¬ 255 < x.val := Nat.not_lt_of_ge (byte x)
private theorem smallField (x : Fin 256) : ¬ Field.modulus ≤ x.val := Nat.not_le_of_lt (below x)
private theorem smallFlag (b : _root_.Bool) : ¬ Field.modulus ≤ b.toNat := Nat.not_le_of_lt (flagBelow b)

private theorem constraint_result (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) :
    runConstraints ctx r.env TypedWitness.pairRelation.constraints =
      if r.answer.amount = r.expected ∧ r.answer.okay = Bool.true then
        .ok () else .error "circuit constraint failed" := by
  with_unfolding_all
    simp! [TypedWitness.pairRelation, Request.env, runConstraints, Expr.eval,
      Value.as, Value.pack, canonical_eq, List.lookup, modulus, Except.pure, Except.bind, Bind.bind,
      Pure.pure, small, smallField, smallFlag, show 1 ≤ ScalarPolicy.maxUint by decide, byte, below,
      flag, flagBelow, sameValue_native_eq,
      show 0 < Field.modulus by decide, show 255 ≤ ScalarPolicy.maxUint by decide]
  by_cases same : r.answer.amount.val = r.expected.val
  · cases r.answer.okay <;> simp [Fin.ext_iff, same]
  · simp [Fin.ext_iff, same, beq_eq_false_iff_ne.mpr same]

private theorem validated (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) :
    TypedWitness.pairRelation.validate (evaluationCapabilities ctx) = .ok () := by
  unfold evaluationCapabilities
  rw [modulus]
  with_unfolding_all rfl

private theorem circuit_result (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) :
    TypedWitness.pairRelation.run ctx r.env =
      if r.answer.amount = r.expected ∧ r.answer.okay = Bool.true then
        .ok (result r.expected) else .error "circuit constraint failed" := by
  have distinct : uniqueNames (r.env.map Prod.fst) = Bool.true := by rfl
  unfold Circuit.run
  rw [validated ctx modulus, constraint_result ctx modulus r, distinct]
  with_unfolding_all
    simp! [TypedWitness.pairRelation, Request.env, List.forIn_cons, Expr.eval,
      Value.as, Value.pack, canonical_eq, List.lookup, modulus, Except.pure, Except.bind, Bind.bind,
      Pure.pure, small, smallField, smallFlag, show 255 ≤ ScalarPolicy.maxUint by decide, byte, below, flagBelow]
  split
  · rename_i valid
    rw [valid.1, valid.2]
    rfl
  · rfl

private theorem disclosed : Disclosure.entrypoint subject.entry = .ok () := by
  with_unfolding_all rfl

/-- A typed call either writes the expected amount with both disclosed fields,
or fails a circuit assertion before performing the write. -/
theorem claim_result (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) :
    subject.entry.run ctx r.env (ledger old) =
      if r.answer.amount = r.expected ∧ r.answer.okay = Bool.true then
        .ok (result r.expected, ledger r.expected) else .error "circuit constraint failed" := by
  have ran : subject.entry.circuit.run ctx r.env = _ := circuit_result ctx modulus r
  unfold Entrypoint.run
  rw [disclosed, ran]
  split
  · with_unfolding_all
      simp! [subject, Subject.entry, TypedWitness.PairWitness, result, ledger, runEffectsWithGuardsAndEnv,
        runEffectsWithEnv, runEffectWithEnv, Expr.eval, Value.as, Value.pack, canonical_eq,
        modulus, show 255 ≤ ScalarPolicy.maxUint by decide, byte, below, small, smallField,
        Except.pure, Except.bind, Bind.bind, Pure.pure]
      rfl
  · rfl

theorem accepted (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) (out : EvalEnv) (after : LedgerState) :
    subject.entry.run ctx r.env (ledger old) = .ok (out, after) ↔
      r.valid ∧ out = result r.expected ∧ after = ledger r.expected := by
  rw [claim_result ctx modulus r old]
  split
  · rename_i ok
    simp [Request.valid, ok, eq_comm]
  · rename_i bad
    simp only [Request.valid, bad, false_and, reduceCtorEq]

private theorem publicInputs (r : Request) :
    subject.publicInputs r.env = [("expected", some (.uint 255 r.expected.val))] := rfl

theorem functional : FunctionalObligation policy := by
  change Correctness subject
  constructor
  · intro before initialized
    exact ⟨0, initialized⟩
  · intro ctx env before out after inv pre success
    obtain ⟨old, rfl⟩ := (show invariant before from inv)
    obtain ⟨modulus, r, rfl⟩ := (show precondition ctx env (ledger old) from pre)
    obtain ⟨valid, returned, written⟩ := (accepted ctx modulus r old out after).mp success
    exact ⟨⟨r, rfl, valid, returned, written⟩, r.expected, written⟩
  · intro ctx env before inv pre active
    obtain ⟨old, rfl⟩ := (show invariant before from inv)
    obtain ⟨r, rfl, valid⟩ := (show enabled ctx env (ledger old) from active)
    exact ⟨_, _, (accepted ctx pre.1 r old _ _).mpr ⟨valid, rfl, rfl⟩⟩
  · let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
    let r : Request := ⟨255, ⟨0, Bool.false⟩, ⟨255, Bool.true⟩⟩
    exact ⟨ctx, r.env, ledger 0, rfl, ⟨rfl, r, rfl⟩, r, rfl, rfl, rfl⟩

theorem privacy : PrivacyObligation policy := by
  intro left right admissibleL admissibleR equal _ covered
  rcases left with ⟨ctx, envL, before⟩
  rcases right with ⟨ctxR, envR, beforeR⟩
  change ctx = ctxR ∧ before = beforeR ∧
    subject.publicInputs envL = subject.publicInputs envR at equal
  obtain ⟨rfl, rfl, publicEq⟩ := equal
  change invariant before ∧ precondition ctx envL before at admissibleL
  change invariant before ∧ precondition ctx envR before at admissibleR
  obtain ⟨⟨old, rfl⟩, modulus, l, rfl⟩ := admissibleL
  obtain ⟨_, _, r, rfl⟩ := admissibleR
  have same : l.expected = r.expected := by
    simpa [publicInputs, Fin.ext_iff] using publicEq
  simp only [policy, ObservationScope.covers, Subject.execute] at covered
  obtain ⟨⟨outL, afterL, runL⟩, ⟨outR, afterR, runR⟩⟩ := covered
  obtain ⟨_, rfl, rfl⟩ := (accepted ctx modulus l old outL afterL).mp runL
  obtain ⟨_, rfl, rfl⟩ := (accepted ctx modulus r old outR afterR).mp runR
  change subject.entry.run ctx l.env (ledger old) = subject.entry.run ctx r.env (ledger old)
  rw [runL, runR, same]

#noctium_register_functional functional for policy
#noctium_register_privacy privacy for policy

end Noctium.SDKPairWitnessVerification
