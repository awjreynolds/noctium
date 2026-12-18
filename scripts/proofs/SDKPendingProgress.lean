import Lean
import proofs.SDKPendingProgress

open Noctium.SDKPendingProgress Noctium.SDKTransactionSurface

run_cmd do
  let env ← Lean.getEnv
  for root in [``no_delivery, ``after_cleanup, ``awaiting_cleanup, ``released_once,
      ``prepared_effect, ``accepted_effect, ``committed_effect] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing pending progress theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def target : Noctium.SDKRecovery.Target := ⟨"attempt", "transaction", "contract"⟩
private def receipt : Noctium.SDKRecovery.Reply := ⟨target, ⟨41, "inclusion", "state"⟩⟩
private def observed : Noctium.SDKReceiptIdentity.Native :=
  ⟨⟨target, .awaitingCas, receipt, true, true, false, false⟩, ⟨42, "head"⟩⟩
private def committed : Noctium.SDKReceiptIdentity.Native :=
  ⟨⟨target, .committed, receipt, true, true, true, true⟩, observed.head⟩

-- The first three fields select the held callback, driver input and late
-- settlement. The remaining fields are caller and explicit cleanup observations.
private def emit (phase mode late : String) (outcome : Outcome)
    (commands progress : List String) (released : List Signal) : IO Unit := do
  let code ← match outcome with
    | .cancelled => pure "cancelled"
    | .providerFailed => pure "provider_failed"
    | .uncertain => pure "uncertain"
    | _ => throw (IO.userError "unexpected interrupted outcome")
  IO.println (String.intercalate "\t" [phase, mode, late, code, toString (hasAttemptId outcome),
    String.intercalate "," commands, String.intercalate "," progress, toString released.length])

def main : IO Unit := do
  for (late, delivery) in [("fulfill", Signal.clear), ("reject", .failed)] do
    let waiting := run .waiting []
    let selected := run .waiting [.deliver .aborted]
    let cleaned := interrupted [] []
    let after := interrupted [] [.deliver delivery]
    unless waiting == (.waiting, []) && selected == (.selected .aborted, []) &&
        cleaned == (.cleaned .aborted, [.aborted]) && after == cleaned do
      throw (IO.userError "wrong callback winner or cleanup")
    let signals := after.2
    for (mode, first, retry) in [("ok", Noctium.SDKPersistence.Driver.Reply.ok, .ok),
        ("retry", .missing, .ok), ("failed", .missing, .missing)] do
      let [some result] := atPrepared first retry signals
        | throw (IO.userError "expected exactly one cancellation decision")
      let trace := Noctium.SDKPersistence.Driver.run .cancel first retry .ok
      let cancels := if trace.retry = .explicitCancel then ["cancel", "cancel"] else ["cancel"]
      emit "Prepared" mode late result ("prepare" :: cancels) ["Prepared"] signals
    for fresh in [true, false] do
      let mode := if fresh then "fresh" else "recovered"
      let commands := if fresh then ["prepare", "checkpoint", "submit"] else ["restore"]
      let progress := if fresh then ["Prepared", "Submitted"] else []
      for (phase, decisions) in [("Accepted", atAccepted target observed committed signals),
          ("Committed", atCommitted target observed committed signals)] do
        let [result] := decisions | throw (IO.userError "expected one decision after exposure")
        let calls := commands ++ ["observe"] ++ if result.commitRequested then ["commit"] else []
        let events := progress ++ ["Accepted"] ++ if result.committedProgress then ["Committed"] else []
        emit phase mode late result.outcome calls events signals
