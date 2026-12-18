import proofs.SDKPersistenceDriver
import Lean

open Lean Noctium.SDKPersistence.Driver

run_cmd do
  let env ← getEnv
  for root in [``handoff_iff, ``cancellation_iff, ``cancellation_retry_iff,
      ``automatic_iff, ``store_sequence] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing journal driver theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def replies : List Reply := [.ok, .missing, .crossed, .digest, .zero, .future]

private def label : Reply → String
  | .ok => "ok"
  | .missing => "missing"
  | .crossed => "crossed"
  | .digest => "digest"
  | .zero => "zero"
  | .future => "future"
  | .stale => "stale"

/-- Last status, visible phase, durable acknowledgement and detachability.
A pending chain request exposes neither a phase nor a durability flag. -/
private def observation : Stop → List String
  | .handoff => ["need_host", "-", "-", "false"]
  | .preparedError => ["step_error", "Prepared", "false", "false"]
  | .submittedError => ["step_error", "Submitted", "false", "false"]
  | .cancelledError => ["step_error", "Cancelled", "false", "false"]
  | .cancelled => ["step_done", "Cancelled", "true", "true"]

private def retryName : Retry → String
  | .none => "none"
  | .automatic => "automatic"
  | .explicitCancel => "explicit"

-- Enumerate every reachable response schedule once. A dash means no request.
def main : IO Unit := do
  for action in [Action.submit, .cancel] do
    for first in replies do
      let retry := retryFor action first
      let repeats := if retry = .none then [none] else replies.map some
      for repeatReply in repeats do
        let second := repeatReply.getD .ok
        let ready := (run action first second .ok).stop = .handoff
        -- Only the changed Submitted record has a previous positive revision.
        let barriers := if ready then (replies ++ [Reply.stale]).map some else [none]
        for barrier in barriers do
          let trace := run action first second (barrier.getD .ok)
          let path := [if action = .submit then "submit" else "cancel", label first,
            (repeatReply.map label).getD "-", (barrier.map label).getD "-", retryName trace.retry]
          IO.println (String.intercalate "\t" (path ++ observation trace.stop))
