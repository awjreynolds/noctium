import proofs.ConfidentialTokenMintFailureRelease

/-! Compare the source diagnostic with the authorized decision channel.
The examples use the deterministic mint test oracles, not a deployed host. -/
namespace OpenZeppelinPort.ConfidentialTokenMintRefusalObserver

open Noctium ConfidentialTokenMintRunExamples
open ConfidentialTokenMintSupply (mintEntry uint128Max)
open ConfidentialTokenMintFailureRelease (Attempt observe decision)

def attempt (first : Nat) : Attempt :=
  ⟨testContext, ("recipient", Value.bytes 32 (first :: List.replicate 31 0)) ::
    (inputs 6 1).drop 1, initial uint128Max⟩

def publicFrame (a : Attempt) : List (String × Option Value) :=
  (mintEntry.circuit.inputs.filter fun i => i.visibility == .«public»).map fun i =>
    (i.name, a.env.lookup i.name)

def diagnostic (a : Attempt) : Option String :=
  match mintEntry.run a.ctx a.env a.state with
  | .ok _ => none
  | .error reason => some reason

/-- Filtering out the private recipient leaves the complete same input tail,
including the private amount and seed. The two executions share their state. -/
theorem same_frame (a b : Fin 256) :
    mintEntry.circuit.inputs.head?.map (fun i => (i.name, i.visibility)) =
      some ("recipient", Visibility.«private») ∧
    (attempt a.val).env.tail = (attempt b.val).env.tail ∧
    (attempt a.val).state = (attempt b.val).state ∧
    publicFrame (attempt a.val) = publicFrame (attempt b.val) := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl⟩

theorem refusal_view (a : Attempt) (reason : String) (failed : diagnostic a = some reason) :
    observe a = (Bool.false, none) := by
  unfold diagnostic at failed
  cases h : mintEntry.run a.ctx a.env a.state with
  | ok value => simp [h] at failed
  | error message => simp [observe, decision, h, Except.isOk, Except.toBool]

set_option maxHeartbeats 2000000 in
theorem recipient_diagnostics :
    diagnostic (attempt 0) = some "circuit constraint failed" ∧
    diagnostic (attempt 1) = some "state transition guard failed" ∧
    diagnostic (attempt 9) = some "scalar conversion exceeds unsigned bound" := by
  with_unfolding_all exact ⟨rfl, rfl, rfl⟩

theorem hidden_refusals :
    observe (attempt 0) = observe (attempt 1) ∧
    observe (attempt 1) = observe (attempt 9) ∧
    diagnostic (attempt 0) ≠ diagnostic (attempt 1) ∧
    diagnostic (attempt 1) ≠ diagnostic (attempt 9) ∧
    diagnostic (attempt 0) ≠ diagnostic (attempt 9) := by
  obtain ⟨zero, missing, overflow⟩ := recipient_diagnostics
  rw [refusal_view _ _ zero, refusal_view _ _ missing, refusal_view _ _ overflow,
    zero, missing, overflow]
  exact ⟨rfl, rfl, by decide, by decide, by decide⟩

end OpenZeppelinPort.ConfidentialTokenMintRefusalObserver
