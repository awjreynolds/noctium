import Quota

/- Callee team. Replace every `sorry`. Keep the statements. -/
namespace QuotaProof
open Noctium Terms Verification

def take : Entrypoint := Quota.entrypoints[0]'(by decide)

def state (left : Nat) : LedgerState := { cells := [("left", .uint most left)] }

theorem takes_twelve : calleeStep testContext take ⟨[], 5, 12⟩ (state 42) = some (state 30) := by
  sorry

theorem sound (ctx : EvalContext) (call : Call) (left : Nat) (after : LedgerState)
    (admitted : Admitted ctx) (canonical : Canonical call) (leftOk : left ≤ most)
    (ran : calleeStep ctx take call (state left) = some after) :
    call.count ≤ left ∧ after = state (left - call.count) := by
  sorry

def certified : CertifiedCallee := ⟨take, state, sound⟩

end QuotaProof
