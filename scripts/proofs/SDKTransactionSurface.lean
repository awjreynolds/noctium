import proofs.SDKTransactionSurface
import Lean

/-! Seven TSV columns for the SDK differential test. The first three select
stimuli. The last four describe the outcome, presence of the attempt ID,
commands and progress. Some replies deliberately challenge the SDK checks
and need not occur in Rust. The examples make no delivery or timing claim. -/

open Lean Noctium.SDKTransactionSurface Noctium.SDKPersistence.Driver

run_cmd do
  let env ← getEnv
  for root in [``request_iff, ``cancelled_iff, ``cancellation_pair, ``uncertain_pair,
      ``restore_iff, ``conflict_without_observation, ``refused_iff,
      ``success_iff, ``progress_iff, ``late_abort_reload] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing SDK transaction theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def resultName : Outcome → String
  | .cancelled => "cancelled"
  | .providerFailed => "provider_failed"
  | .uncertain => "uncertain"
  | .conflicted => "conflicted"
  | .rejected => "rejected"
  | .success _ => "success"

private def emit (group mode input : String) (outcome : Outcome)
    (commands progress : List String) : IO Unit :=
  IO.println (String.intercalate "\t" [group, mode, input, resultName outcome,
    toString (hasAttemptId outcome), String.intercalate "," commands,
    if progress.isEmpty then "-" else String.intercalate "," progress])

private def pre : IO Unit := do
  for checkpoint in [false, true] do
    for (reason, why) in [("abort", Signal.aborted), ("throw", .failed)] do
      let mode := (if checkpoint then "checkpoint-" else "prepared-") ++ reason
      let start := if checkpoint then ["prepare", "checkpoint"] else ["prepare"]
      for (input, first, repeated) in [("ok", Reply.ok, Reply.ok),
          ("retry", .missing, .ok), ("failed", .missing, .missing)] do
        let trace := run (action why) first repeated .ok
        let cancels := if trace.retry = .explicitCancel then ["cancel", "cancel"] else ["cancel"]
        let some result := before why first repeated .ok
          | throw (IO.userError "unexpected handoff on attempted cancellation")
        emit "pre" mode input result (start ++ cancels) ["Prepared"]
  -- Only a handoff gets a subsequent lost response. Both earlier barrier
  -- failures stop at submit without any chain request.
  for (input, first, submitted) in [("prepared-error", Reply.missing, Reply.ok),
      ("submitted-error", .ok, .missing), ("lost", .ok, .ok)] do
    let outcome := (before .clear first .missing submitted).getD .uncertain
    emit "pre" "submit" input outcome ["prepare", "checkpoint", "submit"] ["Prepared"]

private def restores : IO Unit := do
  for (mode, phase) in [("Submitted", Phase.submitted), ("Uncertain", .uncertain),
      ("AwaitingCas", .awaitingCas), ("Committed", .committed), ("Conflicted", .conflicted),
      ("Rejected", .rejected), ("Prepared", .prepared), ("Cancelled", .cancelled)] do
    for (input, check) in [("ok", Check.ok), ("undurable", .undurable),
        ("crossed", .crossed), ("error", .error)] do
      let out := restore phase check
      -- Force a step_error at the first observation on every continuing path.
      let commands := if out.isNone then ["restore", "observe"] else ["restore"]
      emit "restore" mode input (out.getD .uncertain) commands []

private def target : Noctium.SDKRecovery.Target := ⟨"attempt", "transaction", "contract"⟩
private def inclusion : Noctium.SDKRecovery.Reply := ⟨target, ⟨41, "inclusion", "state"⟩⟩
private def observed : Noctium.SDKReceiptIdentity.Native :=
  ⟨⟨target, .awaitingCas, inclusion, true, true, false, false⟩, ⟨42, "head"⟩⟩
private def committed : Noctium.SDKReceiptIdentity.Native :=
  ⟨⟨target, .committed, inclusion, true, true, true, true⟩, observed.head⟩

private def commits : IO Unit := do
  let changed := { committed with head := ⟨43, "different"⟩ }
  let undurable := { committed with status := { committed.status with durableAcknowledged := false } }
  let endStep := finish target observed
  for fresh in [true, false] do
    let mode := if fresh then "fresh" else "recovered"
    let start := if fresh then ["prepare", "checkpoint", "submit"] else ["restore"]
    let initial := if fresh then ["Prepared", "Submitted"] else []
    for (input, result) in [("ok", endStep committed .clear .clear),
        ("accepted-abort", endStep committed .aborted .clear),
        ("accepted-throw", endStep committed .failed .clear),
        ("commit-abort", endStep committed .clear .beforeProgress),
        ("committed-abort", endStep committed .clear .callbackAbort),
        ("committed-throw", endStep committed .clear .callbackFailure),
        ("changed-head", endStep changed .clear .clear),
        ("conflict", refused .clear .conflicted .ok),
        ("rejected", refused .clear .rejected .ok),
        ("undurable", endStep undurable .clear .clear)] do
      let commands := start ++ ["observe"] ++ if result.commitRequested then ["commit"] else []
      let progress := initial ++ ["Accepted"] ++ if result.committedProgress then ["Committed"] else []
      emit "commit" mode input result.outcome commands progress

def main : IO Unit := do
  pre
  restores
  commits
