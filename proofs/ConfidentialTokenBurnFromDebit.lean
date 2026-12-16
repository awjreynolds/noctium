import proofs.ConfidentialTokenBurnFromOpening
import proofs.ConfidentialTokenBurnFromRemainder
import proofs.ConfidentialTokenBurnFromOutputs

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation

variable {G : Type} {ctx : EvalContext}

/-- The actual spender input points and all four returned coordinates encode
the two sides of the same subtraction. This is a circuit observation. It does
not assume that a host supplied the correct ledger record. -/
theorem burnFrom_circuit_debit (model : TransferJubjubModel ctx G) (env values : EvalEnv)
    (run : burnFromEntry.circuit.run ctx env = .ok values) :
    ∃ amount value scalar old1 old2 next1 next2,
      env.lookup "value" = some (.uint uint128Max value) ∧
      env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) amount) ∧
      value ≤ amount ∧ amount ≤ uint128Max ∧ scalar < Jubjub.scalarOrder ∧
      (encryptionScalarExpr "$helper11").eval ctx env = .ok scalar ∧
      env.lookup "spenderC1" = some (.jubjubPoint old1.1 old1.2) ∧
      env.lookup "spenderC2" = some (.jubjubPoint old2.1 old2.2) ∧
      values.lookup "result.nextSpenderC1X" = some (.native next1.1) ∧
      values.lookup "result.nextSpenderC1Y" = some (.native next1.2) ∧
      values.lookup "result.nextSpenderC2X" = some (.native next2.1) ∧
      values.lookup "result.nextSpenderC2Y" = some (.native next2.2) ∧
      model.base.decrypt scalar old1 old2 = model.base.encode amount ∧
      model.base.decrypt scalar next1 next2 = model.base.encode (amount - value) := by
  obtain ⟨old1, old2, amount, scalar, a, b, witnessAt, bound, small, derived, opened⟩ :=
    burnFrom_opening_inputs model env values run
  obtain ⟨other, value, finalEnv, old, requested, _, enough, trace, stored, satisfied⟩ :=
    burnFrom_witness_limit ctx env values run
  cases Option.some.inj (old.symm.trans witnessAt)
  obtain ⟨next1, next2, x, y, remaining⟩ := burnFrom_remainder model env finalEnv scalar _
    derived (Nat.le_trans (Nat.sub_le _ _) bound) trace stored satisfied
  obtain ⟨x1, y1, x2, y2⟩ :=
    burnFrom_spender_outputs ctx env values finalEnv next1 next2 run trace x y
  exact ⟨_, _, _, _, _, _, _, requested, witnessAt, enough, bound, small, derived,
    a, b, x1, y1, x2, y2, opened, remaining⟩

/-- Bind the registered spender, return values and supply change to the
successful entry. The owner copy and the before/after nested map reads and
writes are separate obligations. -/
theorem burnFrom_spender_debit_matches_supply (model : TransferJubjubModel ctx G)
    (env outputs : EvalEnv) (state next : LedgerState) (supply : Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ spender amount value scalar old1 old2 next1 next2,
      SpenderBinding ctx env outputs state spender ∧
      env.lookup "value" = some (.uint uint128Max value) ∧
      env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) amount) ∧
      value ≤ amount ∧ amount ≤ uint128Max ∧ value ≤ supply ∧
      (encryptionScalarExpr "$helper11").eval ctx env = .ok scalar ∧
      env.lookup "spenderC1" = some (.jubjubPoint old1.1 old1.2) ∧
      env.lookup "spenderC2" = some (.jubjubPoint old2.1 old2.2) ∧
      outputs.lookup "result.nextSpenderC1X" = some (.native next1.1) ∧
      outputs.lookup "result.nextSpenderC1Y" = some (.native next1.2) ∧
      outputs.lookup "result.nextSpenderC2X" = some (.native next2.1) ∧
      outputs.lookup "result.nextSpenderC2Y" = some (.native next2.2) ∧
      model.base.decrypt scalar old1 old2 = model.base.encode amount ∧
      model.base.decrypt scalar next1 next2 = model.base.encode (amount - value) ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - value)) ∧
      amount - (amount - value) = supply - (supply - value) := by
  have result : ∃ values returned, burnFromEntry.circuit.run ctx env = .ok values ∧
      outputs = values ++ returned := by
    unfold Entrypoint.run at run
    cases disclosure : Disclosure.entrypoint burnFromEntry with
    | error diagnostic => rw [disclosure] at run; contradiction
    | ok accepted =>
      cases accepted
      rw [disclosure] at run
      simp only [Bind.bind, Except.bind] at run
      obtain ⟨values, circuit, remaining⟩ := bind_ok run
      obtain ⟨⟨_, _⟩, _, returned⟩ := bind_ok remaining
      obtain ⟨ret, _, doneRun⟩ := bind_ok returned
      cases doneRun
      exact ⟨_, _, circuit, rfl⟩
  obtain ⟨values, returned, circuit, shape⟩ := result
  obtain ⟨amount, value, scalar, one, two, after1, after2, requested, original, enough,
    bound, _, derived, a, b, x1, y1, x2, y2, opened, remaining⟩ :=
    burnFrom_circuit_debit model env values circuit
  obtain ⟨spender, binding, available, written, _⟩ := burnFrom_bound_supply ctx env outputs
    state next supply value modulus supplyCell requested supplyBound
    (Nat.le_trans enough bound) run
  refine ⟨spender, amount, value, scalar, one, two, after1, after2, binding, requested,
    original, enough, bound, available, derived, a, b, ?_, ?_, ?_, ?_, opened, remaining,
    written, by omega⟩
  all_goals simp only [shape, List.lookup_append, x1, y1, x2, y2] <;> rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom
