import proofs.ConfidentialTokenMintProcessorOperation
import proofs.ConfidentialTokenMintPair

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorPair

open Noctium Noctium.Verification NativeRelation AtomicPair
open ConfidentialTokenMintProcessorTyped (TypedState observe)
open ConfidentialTokenMintInputCompleteness (Inputs)
open ConfidentialTokenMintNativeReads (recipient)
open ConfidentialTokenMintSourceInputs (environment)
open ConfidentialTokenMintCaller (Request Valid countCell successor)
open ConfidentialTokenMintPair (Intent pair agrees)

/-- The callee receives the nine source inputs reconstructed from the
processor. The seed comes from the private tape, never the caller. -/
def recovered (final : TypedState) (streams : InputStreams) : Inputs :=
  let a := (observe final).native
  ⟨recipient a, (a "%input_value").val,
    ((a "%input_recipientPk_x").val, (a "%input_recipientPk_y").val),
    ((a "%input_previousC1X").val, (a "%input_previousC1Y").val),
    ((a "%input_previousC2X").val, (a "%input_previousC2Y").val),
    (a "%input_epoch").val, streams.privateValues.map Fin.val⟩

theorem recovered_source (final : TypedState) (streams : InputStreams) :
    (recovered final streams).source = environment (observe final) streams := rfl

variable {ctx : EvalContext} {intent : Intent} {req : Request} {digest : Nat}
  {final : TypedState} {streams : InputStreams} {count : Nat}
  {s : Snapshot LedgerState LedgerState} {id : IntentId}

/-- Match an independently reconstructed recipient and amount. Comparing
private inputs avoids any assumption of collision-free commitments. -/
theorem agreed_inputs (same : agrees intent req (recovered final streams) = Bool.true) :
    req.opening = intent.opening ∧ req.recipient = recipient (observe final).native ∧
    req.value = ((observe final).native "%input_value").val := by
  simp only [agrees, decide_eq_true_eq] at same
  exact same.2.2.2.2

theorem mismatch_preserves_snapshot
    (bad : req.opening ≠ intent.opening ∨ req.recipient ≠ recipient (observe final).native ∨
      req.value ≠ ((observe final).native "%input_value").val)
    (decision : _root_.Bool) :
    settle (pair ctx intent req (recovered final streams)) id decision s = s := by
  apply ConfidentialTokenMintPair.mismatch
  cases h : agrees intent req (recovered final streams)
  · rfl
  · obtain ⟨opening, address, amount⟩ := agreed_inputs h
    exact False.elim (bad.elim (· opening) (fun tail => tail.elim (· address) (· amount)))

/-- A fresh accepted intent increments the caller once. The same identifier
cannot increment either side again from the resulting snapshot. -/
theorem commit_once {next : LedgerState} {outputs : EvalEnv}
    (fresh : id ∉ s.spent) (valid : Valid ctx req intent.token.address digest)
    (same : agrees intent req (recovered final streams) = Bool.true)
    (route : s.caller.cells.lookup "route" = some (.bytes 32 intent.token.address))
    (stored : s.caller.trees.lookup "issuanceCount" = some (countCell count))
    (room : count < 2 ^ 64 - 1)
    (minted : ConfidentialTokenMintSupply.mintEntry.run ctx
      (recovered final streams).source s.callee = .ok (outputs, next)) :
    let calls := pair ctx intent req (recovered final streams)
    let result : Snapshot LedgerState LedgerState := ⟨successor s.caller count, next, id :: s.spent⟩
    commit calls id Bool.true s = some result ∧
    result.caller.trees.lookup "issuanceCount" = some (countCell (count + 1)) ∧
    (∀ decision, settle calls id decision result = result) ∧
    settle calls id Bool.false s = s := by
  have committed := ConfidentialTokenMintPair.compose fresh valid same route stored room minted
  refine ⟨committed, ?_, replay _ committed, rejected _⟩
  simp [successor, updateAssoc]

end OpenZeppelinPort.ConfidentialTokenMintProcessorPair
