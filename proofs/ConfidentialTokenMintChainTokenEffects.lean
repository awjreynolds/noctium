import proofs.ConfidentialTokenMintChainObserver

namespace OpenZeppelinPort.ConfidentialTokenMintChainObserver

open Noctium Noctium.Verification AtomicPair
open ConfidentialTokenMintCaller (run_success)
open ConfidentialTokenMintPair (calls)
open ConfidentialTokenMintPairRelease (Attempt result)
open ConfidentialTokenMintSupply (mintInitial mint_operation_success supplyUpdatedState uint128Max)

/-- This frame retains the source evaluator's existing shielded claims and token
mint records. The three transaction-local unshielded accumulators are empty. -/
def SourceTokenFrame (before after : LedgerState) : Prop :=
  after.shieldedClaims = before.shieldedClaims ∧
  after.shieldedMints = before.shieldedMints ∧
  after.unshieldedMints = before.unshieldedMints ∧
  after.unshieldedInputs = [] ∧
  after.unshieldedOutputs = [] ∧
  after.unshieldedSpendClaims = []

/-- The ordered states of a successful reviewed mint pair retain this frame
for both sides. The application's total supply and encrypted balance updates
use contract storage. Wallet funding and fees are outside the source state. -/
theorem committed_source_token_frame {a : Attempt} {next : Snapshot LedgerState LedgerState}
    (modulus : a.ctx.modulus = Field.modulus)
    (supply : Nat)
    (supplyCell : a.start.callee.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (ok : result a = some next) :
    SourceTokenFrame (successView a next).callerStates.1 (successView a next).callerStates.2 ∧
    SourceTokenFrame (successView a next).tokenStates.1 (successView a next).tokenStates.2 := by
  obtain ⟨_, _, outputs, caller, _, minted⟩ := calls ok
  obtain ⟨_, count, _, _, callerNext, _⟩ := run_success caller
  obtain ⟨_, _, _, _, _, _, _, _, mint⟩ := mint_operation_success
    a.ctx a.inputs.source outputs a.start.callee next.callee a.inputs.recipient
    supply a.inputs.value modulus supplyCell supplyBound rfl rfl minted
  constructor
  · change SourceTokenFrame a.start.caller next.caller
    rw [callerNext]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · let base := supplyUpdatedState (mintInitial a.start.callee) (supply + a.inputs.value)
    change SourceTokenFrame a.start.callee {next.callee with trees := base.trees}
    rw [mint.frame.outsideTrees]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms committed_source_token_frame

end OpenZeppelinPort.ConfidentialTokenMintChainObserver
