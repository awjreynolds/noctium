import proofs.SDKPairArgumentsPolicy
import proofs.SDKPairWitnessVerification

namespace Noctium.SDKPairArgumentsVerification

open Verification
open SDKPairWitnessVerification (initial invariant precondition enabled)

theorem source_layout :
    subject.contract.name = "TypedWitness.PairCallArguments" ∧ subject.entry.name = "claim" ∧
    subject.entry.circuit = TypedWitness.pairRelation ∧
    subject.entry.callInputs = ["request.amount", "request.okay"] ∧
    subject.entry.callInputViews = [⟨"request", [("request.amount", .uint 255), ("request.okay", .bool)]⟩] ∧
    subject.entry.callArguments.map (fun i => (i.name, i.ty, i.visibility)) =
      [("request.amount", .native, .«private»), ("request.okay", .native, .«private»)] ∧
    subject.entry.returns.map (fun o => (o.name, o.ty)) = [("amount", .uint 255)] ∧
    subject.entry.returnViews = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem argument_values (r : Request) : selectedArguments r.env = some (arguments r) := rfl

private theorem disclosed : Disclosure.entrypoint subject.entry = .ok () := by
  with_unfolding_all rfl

private theorem original_disclosed :
    Disclosure.entrypoint SDKPairWitnessVerification.subject.entry = .ok () := by
  with_unfolding_all rfl

/-- Both declarations evaluate the same circuit and write. The selected
entrypoint additionally evaluates the UInt8 return after the write. -/
theorem claim_result (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) :
    subject.entry.run ctx r.env (ledger old) =
      if r.answer.amount = r.expected ∧ r.answer.okay = Bool.true then
        .ok (result r.expected, ledger r.expected)
      else .error "circuit constraint failed" := by
  have prior := SDKPairWitnessVerification.claim_result ctx modulus r old
  unfold Entrypoint.run at prior ⊢
  rw [disclosed, show subject.entry.circuit = TypedWitness.pairRelation from rfl]
  rw [original_disclosed] at prior
  cases circuit : TypedWitness.pairRelation.run ctx r.env with
  | error message =>
    have step : SDKPairWitnessVerification.subject.entry.circuit.run ctx r.env = .error message := circuit
    rw [step] at prior
    change Except.error message = _ at prior
    change Except.error message = _
    split at prior <;> simp_all
  | ok outputs =>
    have step : SDKPairWitnessVerification.subject.entry.circuit.run ctx r.env = .ok outputs := circuit
    rw [step] at prior
    let effects := runEffectsWithGuardsAndEnv {ctx with pagedBindings := [], pagedBindingsV2 := []}
      subject.entry.effects subject.entry.effectGuards (outputs ++ r.env) (ledger old)
    change (effects >>= _) = _ at prior
    cases h : effects with
    | error message =>
      change (effects >>= _) = _
      rw [h] at prior ⊢
      change Except.error message = _ at prior
      change Except.error message = _
      split at prior <;> simp_all
    | ok pair =>
      obtain ⟨finalEnv, state⟩ := pair
      rw [h] at prior
      change Except.ok (outputs ++ [], state) = _ at prior
      rw [List.append_nil] at prior
      split at prior
      · rename_i valid
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj prior)
        rw [ite_eq_left valid]
        have done : runEffectsWithGuardsAndEnv {ctx with pagedBindings := [], pagedBindingsV2 := []}
            subject.entry.effects subject.entry.effectGuards
            (SDKPairWitnessVerification.result r.expected ++ r.env) (ledger old) =
            .ok (SDKPairWitnessVerification.result r.expected ++ r.env, ledger r.expected) := by
          with_unfolding_all
            simp! [subject, Subject.entry, TypedWitness.PairCallArguments,
            SDKPairWitnessVerification.result, ledger, SDKPairWitnessVerification.ledger,
            runEffectsWithGuardsAndEnv, runEffectsWithEnv, runEffectWithEnv, Entrypoint.evalReturns,
            Expr.eval, Value.as, Value.pack, canonical_eq, modulus,
            show 255 ≤ ScalarPolicy.maxUint by decide, Nat.le_of_lt_succ r.expected.isLt,
            Nat.lt_trans r.expected.isLt (show 256 < Field.modulus by decide),
            Except.pure, Except.bind, Bind.bind, Pure.pure]
            rfl
        change (runEffectsWithGuardsAndEnv {ctx with pagedBindings := [], pagedBindingsV2 := []}
          subject.entry.effects subject.entry.effectGuards
          (SDKPairWitnessVerification.result r.expected ++ r.env) (ledger old) >>= _) = _
        rw [done]
        with_unfolding_all
          simp! [subject, Subject.entry, TypedWitness.PairCallArguments, result,
            SDKPairWitnessVerification.result, Entrypoint.evalReturns, Expr.eval, Value.as, Value.pack,
            canonical_eq, modulus, show 255 ≤ ScalarPolicy.maxUint by decide,
            Nat.le_of_lt_succ r.expected.isLt, Nat.lt_trans r.expected.isLt (show 256 < Field.modulus by decide),
            Nat.not_le_of_lt (Nat.lt_trans r.expected.isLt (show 256 < Field.modulus by decide)),
            Except.pure, Except.bind, Bind.bind, Pure.pure]
      · contradiction

theorem accepted (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) (out : EvalEnv) (after : LedgerState) :
    subject.entry.run ctx r.env (ledger old) = .ok (out, after) ↔
      r.valid ∧ out = result r.expected ∧ after = ledger r.expected := by
  rw [claim_result ctx modulus r old]
  split
  · rename_i ok
    simp [SDKPairWitnessVerification.Request.valid, ok, eq_comm]
  · rename_i bad
    simp only [SDKPairWitnessVerification.Request.valid, bad, false_and, reduceCtorEq]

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
    exact ⟨⟨r, rfl, valid, argument_values r, returned, written⟩, r.expected, written⟩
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

end Noctium.SDKPairArgumentsVerification
