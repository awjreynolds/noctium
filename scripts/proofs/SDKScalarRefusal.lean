import proofs.SDKScalarImpact
import proofs.SDKScalarRefusal

open Lean Noctium Noctium.Witness.Semantics Noctium.SDKScalarRecording
open Noctium.SDKScalarRefusal
open Noctium.SDKScalarControlElaboration (calls)

run_cmd do
  let env ← getEnv
  for root in [``cache_refusal, ``lookup_refusal, ``boundary_iff,
      ``SDKScalarRefusal.success_iff, ``cache_replay, ``lookup_replay] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing ScalarWitness refusal theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def exercise (control : Json) (x seed cache lookup : Fin 256) : Except String Unit := do
  let provider : Provider := fun req =>
    let isRead := req.name == "cache"
    let wanted := if isRead then cacheRequest else lookupRequest seed
    if req.name == wanted.name && req.operation == wanted.operation &&
        req.capability == wanted.capability && req.privateKey == wanted.privateKey &&
        req.stagedState == wanted.stagedState && req.arguments == wanted.arguments then
      .value (value (if isRead then cache else lookup))
    else .failure "crossed request"
  let inv ← recordInvocation {} 4096 ctx TypedWitness.scalarProgram "scalar" (inputs x seed) [] grants provider
  let obs := inv.observation
  let replay ← Internal.runReplay {} 4096 ctx inv (inputs x seed)
  match replayInvocation {} 4096 ctx inv (inputs x seed) with
  | .ok report => unless cache == 1 && report.execution.result == obs.result do
      throw "replay accepted a different execution"
  | .error message => unless cache != 1 && message == differingReplay do throw message
  let r := answers x seed cache lookup
  let some outcome := SDKScalarControl.run control r | throw "unexpected control refusal"
  let erased := replay.execution
  unless erased.stagedState.isEmpty && erased.journal.isEmpty && erased.tape == obs.tape &&
      erased.cursor == obs.cursor do throw "erased state, cursor or tape changed"
  if cache != 1 || lookup != x then
    unless obs.journal == [("cache/last", value 1)] && obs.stagedState == obs.journal &&
        replay.completeInputs.isEmpty do throw "wrong diagnostic stage or failed input map"
  if cache != 1 then
    -- This pre-record failure lies outside replay admission. The empty tape
    -- exhausts at the first request. The control still waits for that reply.
    unless obs.result == .failure cacheError && obs.cursor == 0 && obs.tape.isEmpty &&
        erased.result == .failure "typed witness replay exhausted its recorded invocation tape" &&
        outcome == .waiting ((calls r).take 1) [("cache/last", 1)] "read-after-stage" do
      throw "cache refusal incorrectly treated as an admitted failed invocation"
  else if lookup != x then
    unless obs.result == .failure lookupError && obs.cursor == 5 && obs.tape == tape lookup seed &&
        erased.result == obs.result &&
        outcome == .failed (calls r) && outcome.invocationWrites.isEmpty do
      throw "lookup assertion refusal lost its tape or retained control writes"
  else
    unless obs.result == .success (value x) && obs.cursor == 5 && obs.tape == tape x seed &&
        obs.journal == [("cache/last", value 1), ("cache/last", value x)] &&
        obs.stagedState == [("cache/last", value x)] &&
        erased.result == obs.result && replay.completeInputs.length == 7 &&
        outcome == .completed (calls r) [("cache/last", x)] x do
      throw "wrong completed invocation"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let planPath := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.impact.json"
  let rawPlan ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile planPath))
  unless Noctium.SDKScalarImpact.matchesPlan rawPlan do
    throw (IO.userError "unexpected ScalarWitness plan")
  let file := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.witness.control.json"
  let control ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  unless SDKScalarReplay.checked &&
      SDKScalarControl.checked control do
    throw (IO.userError "changed ScalarWitness admission, erasure or control")
  for (x, seed) in ([(0, 255), (1, 1), (14, 7), (255, 0)] : List (Fin 256 × Fin 256)) do
    for cache in [0, 1, 255] do
      for lookup in [x, x + 1, x - 1] do
        IO.ofExcept (exercise control x seed cache lookup)
  IO.println "ScalarWitness recorder and checked control agreed on 4 successes, 24 cache refusals and 8 lookup refusals."
