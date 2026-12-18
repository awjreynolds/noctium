import proofs.SDKTerminalPersistence

open Noctium.SDKPersistence Noctium.SDKTerminalPersistence

/-! Compare stopped same-driver steps after a successful private CAS.
The Rust replay separately checks the real receipt, mailbox and private revision. -/

private def terminalStatus (terminal : Terminal) (state : State) : List String :=
  let done := detachable terminal state
  [if done then "step_done" else "step_error", "Committed", "true",
    toString state.runtimeAcknowledged, toString done, toString done,
    toString state.observedReceipt.isSome, toString (publish terminal state).isSome]

private def retryFields (decision : Decision) : Except String (List String) := do
  match decision with
  | .retained revision => pure ["retained", toString revision]
  | .written entry => pure ["written", toString entry.revision]
  | .refused => throw "identical terminal retry was refused"

private def terminalSchedule (scenario : String) (fault : Fault)
    (runtimeAck : Bool := true) : Except String (List String) := do
  let terminal : Terminal := ⟨1, [4], 7⟩
  let trace := run terminal ⟨3, [3]⟩ fault 1 2 runtimeAck
  let row := [scenario, toString trace.failed.stored.revision] ++ terminalStatus terminal trace.failed ++
    (← retryFields trace.decision) ++ terminalStatus terminal trace.done
  if runtimeAck then return row
  let (decision, done) := retryRuntime terminal trace.done 3 true
  return row ++ (← retryFields decision) ++ terminalStatus terminal done

def main : IO Unit := do
  for (scenario, fault) in [("before-write", Fault.beforeWrite), ("after-write", Fault.afterWrite),
      ("wrong-digest", Fault.wrongDigest), ("stale-revision", Fault.staleRevision)] do
    let row ← IO.ofExcept (terminalSchedule scenario fault)
    IO.println (String.intercalate "\t" row)
  let row ← IO.ofExcept (terminalSchedule "crossed-runtime-id" .afterWrite false)
  IO.println (String.intercalate "\t" row)
