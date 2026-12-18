import proofs.EligibilityEscrowPair

open Lean Noctium
open Noctium.Verification.NativeRelation (scalar)
open Noctium.EligibilityEscrowPair (Request submit)
open Noctium.EligibilityEscrowCompositionProof
  (attempt observedCredit registryBefore testContext vaultBefore)
open Noctium.EligibilityEscrowAuthenticated (fundedChild observedUsed observedLocked observedPayee)

private structure PublicStep where
  accepted : _root_.Bool
  used : _root_.Bool
  locked : Nat
  credited : Nat
  payee : Nat
  deriving ToJson

private def project (accepted : _root_.Bool) (owners : LedgerState × LedgerState) :
    Except String PublicStep := do
  let some used := observedUsed owners.1 | throw "missing registry used flag"
  let some locked := observedLocked owners.2 | throw "missing vault locked balance"
  let some credited := observedCredit owners.2 | throw "missing vault credited balance"
  let some payee := observedPayee owners.2 | throw "missing vault payee"
  return ⟨accepted, used, locked, credited, payee⟩

def main (arguments : List String) : IO Unit := do
  let reduced ← match arguments with
    | [] => pure Bool.false
    | ["--reduced"] => pure Bool.true
    | _ => throw (IO.userError "expected no arguments or --reduced")
  unless fundedChild.commitment == 51 do
    throw (IO.userError "the funded fixture commitment changed")
  let request : Request := ⟨scalar 11, scalar 7, scalar 33, scalar 9⟩
  let good := [fundedChild, fundedChild]
  let children := if reduced then good else {fundedChild with commitment := 52} :: good
  let mut owners := (registryBefore, vaultBefore)
  let mut steps : Array PublicStep := #[]
  for child in children do
    let (accepted, next) := attempt (submit testContext request child) owners
    steps := steps.push (← IO.ofExcept (project accepted next))
    owners := next
  IO.println (toJson steps).compress
