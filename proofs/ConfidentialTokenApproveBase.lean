import proofs.ConfidentialTokenBurnFromKey
import proofs.ConfidentialTokenTransferConservation

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace

def approveEntry : Entrypoint := OpenZeppelinPort.ConfidentialToken.entrypoints[12]'(by decide)

theorem approve_source : approveEntry.circuit = approveEscrow := by
  unfold approveEntry
  with_unfolding_all rfl

def approvalSteps := stepsFuel 128 (approveEscrow.outputs[0]'(by decide)).value

theorem approve_operations :
    approveEntry.name = "approve" ∧ approveEntry.pagedBindings = [] ∧
    approveEntry.pagedBindingsV2 = [] ∧
    (approveEntry.effectGuards.isEmpty ||
      approveEntry.effectGuards.length == approveEntry.effects.length) = _root_.Bool.true ∧
    approveEntry.effectGuards.all Option.isNone = _root_.Bool.false := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Both registered key checks precede the conditional escrow initialization. -/
theorem approve_checks_from_run (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (run : approveEntry.run ctx env state = .ok (outputs, next)) :
    ∃ values returned after,
      approveEntry.circuit.run ctx env = .ok values ∧ outputs = values ++ returned ∧
      runEffectsWithEnv (mintEffectContext ctx) (approveEntry.effects.take 14)
        (values ++ env) (ConfidentialTokenBurn.initial state) = .ok after := by
  obtain ⟨_, legacy, v2, aligned, guarded⟩ := approve_operations
  exact ConfidentialTokenBurnFrom.entry_checks_from_run _ 14 legacy v2 aligned guarded
    (by with_unfolding_all rfl) ctx env outputs state next run

theorem approve_read_fresh {ctx : EvalContext} {env values : EvalEnv}
    (circuit : approveEntry.circuit.run ctx env = .ok values)
    (names : List String)
    (unused : (approveEntry.circuit.inputs.map Input.name ++
      approveEntry.circuit.outputs.map Output.name).all
        (fun n => !(names.contains n)) = _root_.Bool.true)
    (name : String) (isRead : name ∈ names) :
    (values ++ env).lookup name = none :=
  ConfidentialTokenBurnFrom.circuit_read_fresh circuit names unused name isRead

end OpenZeppelinPort.ConfidentialTokenApprove
