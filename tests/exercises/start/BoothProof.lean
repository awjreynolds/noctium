import Booth

/- Caller team. Replace every `sorry`. Keep the statements. -/
namespace BoothProof
open Noctium Terms Verification

def sell : Entrypoint := Booth.entrypoints[0]'(by decide)

def state (address : List Nat) (sold : Nat) : LedgerState :=
  { cells := [("sold", .uint most sold), ("quota", .bytes 32 address)] }

def address : List Nat := List.replicate 32 1

theorem sells_twelve : callerStep testContext sell ⟨address, 5, 12⟩ (state address 3) =
    some (⟨address, takeSelector, 12⟩, state address 15) := by
  sorry

theorem sound (ctx : EvalContext) (call : Call) (address : List Nat) (sold : Nat) (claim : Claim)
    (after : LedgerState) (admitted : Admitted ctx) (canonical : Canonical call)
    (length : address.length = 32) (bytes : address.all (· ≤ 255) = Bool.true)
    (soldOk : sold ≤ most)
    (ran : callerStep ctx sell call (state address sold) = some (claim, after)) :
    ({call with address} : Call).claim ctx = some claim ∧
      sold + call.count ≤ most ∧ after = state address (sold + call.count) := by
  sorry

def certified : CertifiedCaller := ⟨sell, state, sound⟩

end BoothProof
