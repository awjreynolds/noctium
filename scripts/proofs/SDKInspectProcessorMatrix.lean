import proofs.SDKConstructorInspectPolicy
import proofs.SDKInitializerElaboration

namespace SDKInspectProcessorMatrix

open Noctium
open SDKConstructorInspectVerification (inputs ledger subject)

private def sourceContext : EvalContext :=
  { modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unexpected poseidon2" }

private def row (seed : Fin 65536) (spent allow : _root_.Bool) (before : LedgerState) :
    Except String String := do
  let columns := [toString seed.val, toString spent.toNat, toString allow.toNat]
  let label := String.intercalate "/" columns
  unless before == ledger seed spent do
    throw s!"{label}: incorrect prior ledger"
  let status ← match subject.entry.run sourceContext (inputs allow) before with
    | .ok (returned, after) => do
      unless allow && !spent && returned == [("amountResult", .uint 65535 seed.val)] &&
          after == ledger seed Bool.true do
        throw s!"{label}: unexpected inspect completion, output or ledger"
      pure "completed"
    | .error "circuit constraint failed" => do
      if allow then throw s!"{label}: unexpected circuit constraint failure"
      pure "constraint"
    | .error "state transition guard failed" => do
      unless allow && spent do throw s!"{label}: unexpected spent guard failure"
      pure "guard"
    | .error message => throw s!"{label}: unexpected inspect failure: {message}"
  return String.intercalate "\t" (columns ++ [status])

def matrix : Except String (Array String) := do
  let seeds : List (Fin 65536) := [0, 1, 255, 256, 32768, 65535]
  let flags : List _root_.Bool := [Bool.false, Bool.true]
  let mut rows := #[]
  for seed in seeds do
    let initialized ← SDKInitializerElaboration.run sourceContext
      (SDKInitializerElaboration.frame (.uint 65535 seed.val))
    unless initialized == ledger seed Bool.false do
      throw s!"{seed.val}: incorrect initialized ledger"
    for spent in flags do
      let before := if spent then ledger seed Bool.true else initialized
      for allow in flags do
        rows := rows.push (← row seed spent allow before)
  return rows

end SDKInspectProcessorMatrix

def main : IO Unit := do
  for line in ← IO.ofExcept SDKInspectProcessorMatrix.matrix do
    IO.println line
