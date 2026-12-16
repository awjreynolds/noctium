import proofs.ConfidentialTokenBurnFromDebit
import proofs.ConfidentialTokenBurnFromRead
import proofs.ConfidentialTokenBurnFromWrite

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation
open ConfidentialTokenOutputFrame (input_unshadowed)

/-- The subtraction trace evaluates the owner address from the original
environment before adding its first helper binding. -/
theorem burnFrom_owner_input (ctx : EvalContext) (env values : EvalEnv)
    (circuit : burnFromEntry.circuit.run ctx env = .ok values) :
    ∃ owner, env.lookup "fromAddress" = some (.bytes 32 owner) ∧
      ConfidentialTokenMintNativeMeaning.ValidDigest owner := by
  obtain ⟨_, _, _, _, _, _, _, steps, _⟩ := burnFrom_witness_limit ctx env values circuit
  have start : limitSteps = ⟨"$helper0", .bytes 32, .ref "fromAddress"⟩ ::
      limitSteps.drop 1 := by with_unfolding_all rfl
  rw [start] at steps
  obtain ⟨owner, fetched, _⟩ := extendCons steps
  exact ⟨owner, bytes_read fetched⟩

private theorem write_action (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx)
      env state burnFromWrite none =
      runEffectWithEnv (mintEffectContext ctx) burnFromWrite env state := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  simp only [burnFromWrite, runEffectWithEnv, bind_pure_comp]
  rfl

/-- All four coordinates in the final tree come from the circuit itself.
The separately appended caller return cannot supply any of these fields. -/
theorem burnFrom_written_escrow (ctx : EvalContext) (env values outputs : EvalEnv)
    (state next : LedgerState) (owner spender : List Nat) (one two : Nat × Nat)
    (ownerAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (x1 : values.lookup "result.nextSpenderC1X" = some (.native one.1))
    (y1 : values.lookup "result.nextSpenderC1Y" = some (.native one.2))
    (x2 : values.lookup "result.nextSpenderC2X" = some (.native two.1))
    (y2 : values.lookup "result.nextSpenderC2Y" = some (.native two.2))
    (circuit : burnFromEntry.circuit.run ctx env = .ok values)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    SpenderEscrow next owner spender one two := by
  have evaluated : ∃ finalEnv, runEffectsWithGuardsAndEnv (mintEffectContext ctx)
      burnFromEntry.effects burnFromEntry.effectGuards (values ++ env)
      (ConfidentialTokenBurn.initial state) = .ok (finalEnv, next) := by
    unfold Entrypoint.run at run
    cases disclosure : Disclosure.entrypoint burnFromEntry with
    | error diagnostic => rw [disclosure] at run; contradiction
    | ok accepted =>
      cases accepted
      rw [disclosure] at run
      simp only [Bind.bind, Except.bind] at run
      obtain ⟨other, computed, remaining⟩ := bind_ok run
      cases Except.ok.inj (computed.symm.trans circuit)
      obtain ⟨⟨finalEnv, finalState⟩, effects, returned⟩ := bind_ok remaining
      obtain ⟨_, _, doneRun⟩ := bind_ok returned
      cases doneRun
      rw [burnFrom_operations.2.1, burnFrom_operations.2.2.1] at effects
      exact ⟨_, effects⟩
  obtain ⟨finalEnv, effects⟩ := evaluated
  obtain ⟨before, input, after, updated, kept, step, trees⟩ :=
    burnFrom_write_frame _ _ _ _ _ _ burnFrom_write_shape effects
  rw [write_action] at step
  have ownerRead := (input_unshadowed ctx _ _ _ "fromAddress" circuit
    (by simp [ownerAt])).trans ownerAt
  have spenderRead := (input_unshadowed ctx _ _ _ "spenderId" circuit
    (by simp [spenderAt])).trans spenderAt
  unfold SpenderEscrow
  rw [trees]
  apply burnFrom_write_escrow _ before after input updated owner spender one two
    (kept _ (by decide) _ ownerRead) (kept _ (by decide) _ spenderRead) _ _ _ _ step
  all_goals apply kept _ (by decide); simp [List.lookup_append, x1, y1, x2, y2]

/-- A missing or mismatched spender record rules out a successful entry,
even if the supplied points would satisfy the circuit in isolation. -/
theorem wrong_escrow_no_successor (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (owner spender : List Nat) (one two : Nat × Nat)
    (ownerAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (oneAt : env.lookup "spenderC1" = some (.jubjubPoint one.1 one.2))
    (twoAt : env.lookup "spenderC2" = some (.jubjubPoint two.1 two.2))
    (mismatch : ¬ SpenderEscrow state owner spender one two) :
    ¬ ∃ outputs next, burnFromEntry.run ctx env state = .ok (outputs, next) := by
  rintro ⟨outputs, next, run⟩
  exact mismatch (burnFrom_checked_escrow ctx env outputs state next owner spender one two
    ownerAt spenderAt oneAt twoAt run)

/-- The same owner and registered spender select both records. Under the
group model the spender's decryption changes by exactly the public supply
decrease. No entering escrow amount, key or ciphertext is assumed. -/
theorem burnFrom_escrow_debit_matches_supply {G : Type} {ctx : EvalContext}
    (model : TransferJubjubModel ctx G) (env outputs : EvalEnv) (state next : LedgerState)
    (supply : Nat) (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ owner spender amount value scalar old1 old2 next1 next2,
      env.lookup "fromAddress" = some (.bytes 32 owner) ∧
      ConfidentialTokenMintNativeMeaning.ValidDigest owner ∧
      SpenderBinding ctx env outputs state spender ∧
      env.lookup "value" = some (.uint uint128Max value) ∧
      env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) amount) ∧
      value ≤ amount ∧ amount ≤ uint128Max ∧ value ≤ supply ∧
      (encryptionScalarExpr "$helper11").eval ctx env = .ok scalar ∧
      scalar < Jubjub.scalarOrder ∧
      SpenderEscrow state owner spender old1 old2 ∧
      SpenderEscrow next owner spender next1 next2 ∧
      model.base.decrypt scalar old1 old2 = model.base.encode amount ∧
      model.base.decrypt scalar next1 next2 = model.base.encode (amount - value) ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - value)) ∧
      amount - (amount - value) = supply - (supply - value) := by
  obtain ⟨values, circuit⟩ := circuit_success run
  obtain ⟨owner, ownerAt, valid⟩ := burnFrom_owner_input ctx env values circuit
  obtain ⟨amount, value, scalar, one, two, after1, after2, request, witnessAt, enough,
    bound, small, derived, oneAt, twoAt, x1, y1, x2, y2, opened, remaining⟩ :=
    burnFrom_circuit_debit model env values circuit
  obtain ⟨spender, binding, available, written, _⟩ := burnFrom_bound_supply ctx env outputs
    state next supply value modulus supplyCell request supplyBound (Nat.le_trans enough bound) run
  have spenderAt : env.lookup "spenderId" = some (.bytes 32 spender) := by
    obtain ⟨_, _, _, _, found, _⟩ := binding
    exact found
  exact ⟨owner, spender, amount, value, scalar, one, two, after1, after2, ownerAt, valid,
    binding, request, witnessAt, enough, bound, available, derived, small,
    burnFrom_checked_escrow ctx env outputs state next owner spender one two
      ownerAt spenderAt oneAt twoAt run,
    burnFrom_written_escrow ctx env values outputs state next owner spender after1 after2
      ownerAt spenderAt x1 y1 x2 y2 circuit run,
    opened, remaining, written, by omega⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom
