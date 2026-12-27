import proofs.SDKScalarImpact
import proofs.SDKScalarStagedRefusal

open Lean Noctium Noctium.Witness.Semantics Noctium.SDKScalarRecording
open Noctium.SDKScalarStagedRefusal

run_cmd do
  let env ← getEnv
  for root in [``lookup_failure, ``lookup_failure_before_handoff] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing ScalarWitness staged refusal theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def verify (control : Json) (x seed : Fin 256) : Except String Unit := do
  let reason := "synthetic lookup refusal"
  let provider (lookupReply : WitnessReply) : Provider := fun request =>
    if request.stagedState != [("cache/last", value 1)] then
      .failure "lookup did not see the initial stage"
    else if request.name == "cache" && request.privateKey == some "cache/last" &&
        request.arguments.isEmpty then
      .value (value 1)
    else if request.name == "lookup" && request.privateKey.isNone &&
        request.arguments == [value seed] then
      lookupReply
    else .failure "unexpected witness request"
  let refused := provider (.failure reason)
  let invocation ← SDKScalarRefusal.record refused x seed
  let recorded := invocation.observation
  unless recorded.result == .failure reason && recorded.cursor == 3 &&
      recorded.tape.map (·.site) == ["read-after-stage", "read-cache", "fetch-value"] &&
      recorded.tape.map (·.reply) == [.value (value 1), .value (value 1), .failure reason] &&
      recorded.journal == [("cache/last", value 1)] &&
      recorded.stagedState == [("cache/last", value 1)] do
    throw "first lookup refusal lost the staged source prefix or recorded extra activity"
  let report ← replayInvocation {} 4096 ctx invocation (inputs x seed)
  unless report.matchesRecordedSource && report.execution.result == .failure reason &&
      report.execution.cursor == 3 && report.execution.tape == recorded.tape &&
      report.execution.stagedState.isEmpty && report.execution.journal.isEmpty &&
      report.completeInputs.isEmpty do
    throw "first lookup refusal changed in erased replay or supplied private data to the entry"
  unless (afterWitness refused x seed 12 (fun _ => Bool.true)).isNone do
    throw "terminal lookup supplied a transaction preparation continuation"
  let good := request x seed
  unless (SDKScalarFinality.frozen control good) == some [("cache/last", toString x.val)] &&
      afterWitness (provider (.value (value x))) x seed 12 (fun _ => Bool.true) == some Bool.true do
    throw "successful lookup lost the final stage or preparation continuation"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let planPath := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.impact.json"
  let rawPlan ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile planPath))
  unless Noctium.SDKScalarImpact.matchesPlan rawPlan do
    throw (IO.userError "unexpected ScalarWitness plan")
  let file := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.witness.control.json"
  let control ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  unless SDKScalarReplay.checked && SDKScalarControl.checked control do
    throw (IO.userError "changed ScalarWitness admission, erasure or control")
  for (x, seed) in ([(0, 255), (1, 1), (14, 7), (255, 0)] : List (Fin 256 × Fin 256)) do
    IO.ofExcept (verify control x seed)
  IO.println "ScalarWitness first lookup refusal checked 2 kernel theorems, 4 refused replays and 4 successful preparations."
