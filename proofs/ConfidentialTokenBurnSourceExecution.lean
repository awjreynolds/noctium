import proofs.ConfidentialTokenBurnSourceTrace
import proofs.ConfidentialTokenBurnLedgerWitness

namespace OpenZeppelinPort.ConfidentialTokenBurn.SourceExecution

open Noctium Verification NativeRelation
open ConfidentialTokenTransferLedger (spendableAt spendableCiphertext)
open CurveWitness (key firstInput secondInput)
open SourceState (Snapshot)
open PrivateTape (Inputs)

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {snap : Snapshot} {i : Inputs}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem same_steps : burnSteps = debitSteps := by
  unfold burnSteps debitSteps OpenZeppelinPort.debitBalance
  with_unfolding_all rfl

private theorem canonical (x : Scalar) : scalar x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

/-- Source evaluation supplies both the curve answers and the spendable
ciphertext written to the ledger. The account and record checks identify
the exact inputs of the witness constructor in the encoded snapshot. -/
theorem prepared
    (modulus : ctx.modulus = Field.modulus)
    (coordinates : ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x,y))
    (bound : SourceTrace.Bound env i)
    (snapshot : SourceState.prepare state = some snap)
    (success : burnEntry.run ctx env state = .ok (outputs, next)) :
    ∃ p : LedgerWitness.Prepared, p.snapshot = snap ∧
      LedgerWitness.prepare ctx state i = some p ∧
      env.lookup "accountId" = some (.bytes 32 p.result.address) ∧
      env.lookup "balanceC1X" = some (.native p.values.a.val) ∧
      env.lookup "balanceC1Y" = some (.native p.values.b.val) ∧
      env.lookup "balanceC2X" = some (.native p.values.c.val) ∧
      env.lookup "balanceC2Y" = some (.native p.values.d.val) ∧
      i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ p.snapshot.roots.supply.val ∧
      spendableAt next p.result.address = some (spendableCiphertext
        p.result.curve.first.1 p.result.curve.first.2
        p.result.curve.second.1 p.result.curve.second.2) := by
  obtain ⟨values, _, circuit, _⟩ := run_steps ctx env outputs state next success
  obtain ⟨base, v, res, steps, evidence⟩ := SourceTrace.extract modulus coordinates bound circuit
  rw [← same_steps] at steps
  obtain ⟨kx, ky, x1, y1, x2, y2⟩ :=
    burn_projections ctx env values base (key v) res.curve.first res.curve.second circuit steps
      evidence.keyAt evidence.firstAt evidence.secondAt
  obtain ⟨⟨entries, root, found⟩, prior⟩ :=
    burn_checked_records ctx env outputs values state next res.address
      (key v) (firstInput v) (secondInput v) evidence.account circuit kx ky
      evidence.x1 evidence.y1 evidence.x2 evidence.y2 success
  have written := burn_written_ciphertext ctx env outputs values state next res.address
    res.curve.first.1 res.curve.first.2 res.curve.second.1 res.curve.second.2
    evidence.account circuit x1 y1 x2 y2 success
  have encoded := ConfidentialTokenBurnFrom.SourceEncoding.sound (SourceState.prepared snapshot).1
  have available := (burn_decreases_supply ctx env outputs state next snap.roots.supply.val
    i.amount.val modulus encoded.supply bound.value
    (Nat.le_sub_one_of_lt snap.roots.supply.isLt) (Nat.le_sub_one_of_lt i.amount.isLt) success).1
  have record : LedgerWitness.readRecord snap res.address = some v := by
    refine LedgerWitness.read_iff.mpr ⟨rfl, ?_, ?_⟩
    · have registered := (encoded.registration.registered res.address (key v) entries root found).2.2
      simpa only [ConfidentialTokenBurnFrom.Registration.encodedKey, key,
        canonical, Reads.Values.keyFields] using registered
    · have stored := SourceState.lookup snapshot (firstInput v) (secondInput v) prior
      simpa only [Settlement.coordinates, firstInput, secondInput, canonical,
        Reads.Values.balance] using stored
  refine ⟨⟨snap,v,res⟩, rfl, ?_, evidence.account,
    evidence.x1, evidence.y1, evidence.x2, evidence.y2, evidence.funds, available, written⟩
  have caller := Prepare.digest_iff.mpr ⟨evidence.caller.identityHash, evidence.caller.validAddress⟩
  simp only [LedgerWitness.prepare, bind, Option.bind, snapshot, caller, record,
    SourceTrace.resolved evidence, pure]

end OpenZeppelinPort.ConfidentialTokenBurn.SourceExecution
