import proofs.ConfidentialTokenMintPreservation
import proofs.ConfidentialTokenMintPair

namespace OpenZeppelinPort.ConfidentialTokenMintPair
open Noctium Noctium.Verification AtomicPair
open ConfidentialTokenMintCaller ConfidentialTokenMintSupply
open ConfidentialTokenMintInputCompleteness (Inputs)

variable {ctx : EvalContext} {intent : Intent} {req : Request} {i : Inputs}
    {id : IntentId} {accepted : _root_.Bool} {s t : Snapshot LedgerState LedgerState}

/-- Within this single-intent projection, exactly one increment identifies
a committed pair. A failed attempt leaves the same count at the caller. -/
theorem increment_iff (count : Nat)
    (before : s.caller.trees.lookup "issuanceCount" = some (countCell count)) :
    (settle (pair ctx intent req i) id accepted s).caller.trees.lookup "issuanceCount" =
      some (countCell (count + 1)) ↔
      ∃ after, commit (pair ctx intent req i) id accepted s = some after := by
  cases h : commit (pair ctx intent req i) id accepted s with
  | none =>
    rw [unchanged _ h, before]
    simp [countCell]
  | some after =>
    obtain ⟨_, _, _, runOk, _, _⟩ := calls h
    obtain ⟨_, n, old, _, _, newCount⟩ := run_success runOk
    rw [before] at old
    cases old
    simp [settle, h, newCount]

/-- The theorem states the callee result using the caller's private recipient
and amount. The projected transition checks these values even if the two
communication commitments collide. -/
theorem committed_credit {G : Type} (model : MintJubjubModel ctx G)
    (supply oldAmount secret : Nat) (pk old1 old2 : Nat × Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : s.callee.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (records : MintEnteringRecords s.callee req.recipient pk.1 pk.2 old1.1 old1.2 old2.1 old2.2)
    (key : model.point pk = model.encode secret)
    (prior : model.decrypt secret old1 old2 = model.encode oldAmount)
    (covered : oldAmount ≤ supply)
    (success : commit (pair ctx intent req i) id accepted s = some t) :
    (∃ count, s.caller.trees.lookup "issuanceCount" = some (countCell count) ∧
      count < 2 ^ 64 - 1 ∧ t.caller = successor s.caller count ∧
      t.caller.trees.lookup "issuanceCount" = some (countCell (count + 1))) ∧
    t.callee.cells.lookup "totalSupply" = some (.uint uint128Max (supply + req.value)) ∧
    oldAmount + req.value ≤ supply + req.value ∧ supply + req.value ≤ uint128Max ∧
    ∃ next1 next2 : Nat × Nat,
      mintPendingAt t.callee req.recipient =
        some (mintPendingCiphertext next1.1 next1.2 next2.1 next2.2) ∧
      model.decrypt secret next1 next2 = model.encode (oldAmount + req.value) ∧
      oldAmount + req.value < Jubjub.scalarOrder ∧
      ∀ candidate, candidate ≤ uint128Max →
        model.decrypt secret next1 next2 = model.encode candidate →
        candidate = oldAmount + req.value := by
  obtain ⟨same, _, outputs, caller, _, mint⟩ := calls success
  refine ⟨(run_success caller).2, ?_⟩
  simp only [agrees, decide_eq_true_eq] at same
  obtain ⟨_, _, _, _, _, recipient, amount⟩ := same
  exact mint_recipient_credit ctx model i.source outputs s.callee t.callee req.recipient supply
    req.value oldAmount secret pk old1 old2 modulus supplyCell supplyBound
    (by rw [recipient]; rfl) (by rw [amount]; rfl) records key prior covered mint


open NativeRelation ConfidentialTokenMintCompleteness ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeMemo (readOutputs)
open ConfidentialTokenMintPlanEvaluation (trace)
open ConfidentialTokenMintImpactMachine (Ledger execute encode)
open ConfidentialTokenMintSourceInputs (reconstruct)
open ConfidentialTokenMintTranscript (instantiateTranscript)

/-- Bind the exact callee projection to the same committed source pair.
The caller's native execution and the host decision require separate checks. -/
theorem committed_execution
    {zkir impact : ArtifactBytes.Bytes} {p : ConfidentialTokenMintRelation.MintProgram}
    {ms : Option (List (List Value))} {old : Option Nat} {before : Ledger}
    (verified : ConfidentialTokenMintSoundness.check zkir impact = Bool.true)
    (program : (ArtifactBytes.parse zkir).bind ConfidentialTokenMintRelation.decode = .ok p)
    {plan : ConfidentialTokenMintImpactPlan.Plan}
    (planBytes : (ArtifactBytes.parse impact).bind ConfidentialTokenMintImpactPlan.decode = .ok plan)
    (laws : ConfidentialTokenMintOracles.Laws ctx) (hash : Hash)
    (history : MintHistory s.callee i.recipient ms old)
    (room : (ms.getD []).length < 2 ^ 64 - 1)
    {supply : Scalar}
    (supplyCell : s.callee.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (supplyBound : supply.val ≤ uint128Max)
    (encoded : encode s.callee = some before)
    (success : commit (pair ctx intent req i) id accepted s = some t) :
    ∃ outputs after, mintEntry.run ctx i.source s.callee = .ok (outputs, t.callee) ∧
      encode t.callee = some after ∧
      ∃ w groups ops,
        Satisfies ctx hash p w i.arguments (i.streams w) groups ∧
        Matched s.callee w ms old ∧
        reconstruct i.arguments (i.streams w) = some i.source ∧
        readOutputs groups = some outputs ∧
        instantiateTranscript ctx plan i.arguments (i.streams w) groups = some ops ∧
        execute before ops = some ⟨after, (trace w.native).reads⟩ := by
  obtain ⟨_, _, outputs, _, _, minted⟩ := calls success
  obtain ⟨after, projected⟩ := ConfidentialTokenMintPreservation.source_execution
    verified program planBytes laws hash i outputs history room supplyCell supplyBound encoded minted
  exact ⟨outputs, after, minted, projected⟩

end OpenZeppelinPort.ConfidentialTokenMintPair
