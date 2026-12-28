import proofs.SDKScalarImpact
import proofs.SDKScalarElaborationJoin

open Lean Noctium Noctium.Witness.Semantics Noctium.SDKScalarRecording
open Noctium.SDKScalarVerification (subject ledger)
open Noctium.SDKScalarElaborationJoin

run_cmd do
  let env ← getEnv
  for root in [``frame_exact, ``recorder_iff, ``completed, ``cache_refused, ``lookup_refused,
      ``evaluate_iff] do
    unless (env.find? root).any (·.isTheorem) do throwError "missing join theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def exercise (control : Json) (x seed cache lookup : Fin 256) : Except String Unit := do
  let provider : Provider := fun req =>
    if req.name == "cache" then .value (value cache)
    else if req.name == "lookup" && req.arguments == [value seed] then .value (value lookup)
    else .failure "unexpected callback"
  let inv ← SDKScalarRefusal.record provider x seed
  let r := SDKScalarRefusal.answers x seed cache lookup
  let some outcome := SDKScalarControl.run control r | throw "missing control outcome"
  let good := cache == 1 && lookup == x
  if good then
    unless inv.observation.result == .success (value x) &&
        inv.observation.journal == [("cache/last", value 1), ("cache/last", value x)] &&
        inv.observation.stagedState == [("cache/last", value x)] &&
        outcome == .completed (SDKScalarControlElaboration.calls r) [("cache/last", x)] x &&
        ((replay provider x seed).toOption.bind (frame? x seed)) == some r.env do throw "source and replay frame disagree"
  else
    match replay provider x seed with
    | .ok report => unless cache == 1 && report.completeInputs.isEmpty && (frame? x seed report).isNone do
        throw "refusal published a frame or matched the wrong source"
    | .error message => unless cache != 1 && message == differingReplay do throw message
    let expected := if cache == 1 then SDKScalarControl.Outcome.failed (SDKScalarControlElaboration.calls r)
      else .waiting ((SDKScalarControlElaboration.calls r).take 1) SDKScalarControl.afterFirstStage "read-after-stage"
    unless outcome == expected do throw "crossed control refusal"
  for old in [0, 17, 255] do
    let direct := (subject.entry.run ctx r.env (ledger old)).toOption
    let joined := evaluate provider x seed old
    let wanted := if good then some ([("result", Value.uint 255 x.val)], ledger x) else none
    unless joined == direct && direct == wanted do throw "changed entry result or total"

/--
error: Application type mismatch: The argument
  raw
has type
  Internal.RawReplay
but is expected to have type
  ReplayReport
in the application
  frame? 14 7 raw
-/
#guard_msgs in
example (raw : Internal.RawReplay) : Option EvalEnv := frame? 14 7 raw

example (report : ReplayReport) : Option EvalEnv := frame? 14 7 report

private def changedCursor : RecordedInvocation :=
  let source := recordFor 14 7
  {source with observation := {source.observation with cursor := 4}}

private def mutations : Except String Nat := do
  let raw ← Internal.runReplay {} 4096 ctx changedCursor (inputs 14 7)
  unless raw.execution.result == .success (value 14) && raw.completeInputs.length == 7 do
    throw "changed cursor did not leave a raw success"
  match replayInvocation {} 4096 ctx changedCursor (inputs 14 7) with
  | .ok _ => throw "changed cursor passed as the recorded run"
  | .error message => unless message == differingReplay do throw message
  let report ← replay (oracle 14) 14 7
  let slots := report.completeInputs
  unless slots.length == 7 do throw "missing slots"
  let mut count := 0
  for changed in [slots.reverse, slots.drop 1, slots ++ slots.take 1] do
    if (frame? 14 7 {report with completeInputs := changed}).isSome then throw "changed slot order or count"
    count := count + 1
  for (slot, i) in slots.zipIdx do
    let other := if slot.visibility == .public then Visibility.private else .public
    for bad in [{slot with name := "other"}, {slot with type := .uint 254}, {slot with visibility := other},
        {slot with value := .scalar (.uint 255 256)}, {slot with value := .scalar (.native 0)}] do
      if (frame? 14 7 {report with completeInputs := slots.set i bad}).isSome then throw "malformed slot"
      count := count + 1
    let wrong := {report with completeInputs := slots.set i {slot with value := value 0}}
    if i < 2 then
      if (frame? 14 7 wrong).isSome then throw "crossed external arguments"
    else
      let some env := frame? 14 7 wrong | throw "well-typed changed reply failed the schema"
      if (subject.entry.run ctx env (ledger 17)).isOk then throw "quoted entry accepted a wrong reply"
    count := count + 1
  for result in [ExecutionResult.failure "assertion", .success (value 13)] do
    let bad : ReplayReport := {report with
      execution := {report.execution with result}, recorded := {report.recorded with result}
      sameResult := rfl, sameCursor := report.sameCursor, sameTape := report.sameTape}
    if (frame? 14 7 bad).isSome then throw "released failed or crossed output"
    count := count + 1
  return count

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let planPath := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.impact.json"
  let rawPlan ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile planPath))
  unless Noctium.SDKScalarImpact.matchesPlan rawPlan do
    throw (IO.userError "unexpected ScalarWitness plan")
  let file := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.witness.control.json"
  let control ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  unless SDKScalarReplay.checked && SDKScalarControl.checked control do
    throw (IO.userError "changed ScalarWitness static checks or control")
  for (x, seed) in ([(0, 255), (1, 1), (14, 7), (255, 0)] : List (Fin 256 × Fin 256)) do
    for (cache, lookup) in [(1, x), (0, x), (1, x + 1)] do
      IO.ofExcept (exercise control x seed cache lookup)
  let count ← IO.ofExcept mutations
  unless count == 47 do throw (IO.userError "incomplete frame mutations")
  IO.println s!"ScalarWitness production replay and quoted entry agreed on 12 successes and 24 refusals. Rejected {count} changes."
