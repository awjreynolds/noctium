import Noctium.Witness.Semantics
import proofs.SDKScalarReplay

open Lean Noctium Noctium.Witness.Semantics Noctium.SDKScalarRecording Noctium.SDKScalarReplay

run_cmd do
  let env ← getEnv
  for root in [``SDKScalarReplay.bound, ``SDKScalarReplay.complete, ``slot_identity,
      ``exact_replay, ``record_then_replay, ``realized] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing ScalarWitness replay theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def controls (a : NativeAdmission) : Except String Nat := do
  let calls := a.host.calls
  let fields := a.host.circuit.inputs
  unless callsOK calls && inputsOK fields do throw "unexpected compiler layout"
  let mut count := 0
  for rows in [calls.reverse, calls.drop 1, calls ++ calls.take 1] do
    if callsOK rows then throw "accepted changed witness inventory"
    count := count + 1
  for (c, i) in calls.zipIdx do
    for bad in [{c with ordinal := i + 1}, {c with site := "other"}, {c with name := "other"},
        {c with path := []}, {c with result := .unit}, {c with inputs := ["other"]},
        {c with guarded := Bool.true}] do
      if callsOK (calls.set i bad) then throw "accepted changed witness binding"
      count := count + 1
  for rows in [fields.reverse, fields.drop 1, fields ++ fields.take 1] do
    if inputsOK rows then throw "accepted changed input inventory"
    count := count + 1
  for (field, i) in fields.zipIdx do
    let other := if field.visibility == .public then Visibility.private else .public
    for bad in [{field with name := "other"}, {field with ty := .uint 254},
        {field with visibility := other}] do
      if inputsOK (fields.set i bad) then throw "accepted changed input"
      count := count + 1
  return count

private def exercise (x seed : Fin 256) : Except String Unit := do
  let inv ← recordInvocation {} 4096 ctx TypedWitness.scalarProgram "scalar" (inputs x seed) [] grants (oracle x)
  let actual ← replayInvocation {} 4096 ctx inv (inputs x seed)
  let report := expected x seed
  let obs := actual.execution
  unless actual.matchesRecordedSource && actual.completeInputs == report.completeInputs &&
      obs.result == report.execution.result && obs.cursor == report.execution.cursor &&
      obs.tape == report.execution.tape && obs.journal.isEmpty && obs.stagedState.isEmpty do
    throw "record and replay disagree with expected execution or bound slots"

def main : IO Unit := do
  let count ← IO.ofExcept do
    unless SDKScalarReplay.checked do throw "ScalarWitness compiler or preflight gate failed"
    let admission ← admitNativeReplay {} TypedWitness.scalarProgram "scalar"
    let count ← controls admission
    unless count == 62 do throw "missing compiler mutation"
    for x in [0, 1, 255] do
      for seed in [0, 1, 255] do
        exercise x seed
    exercise 14 7
    return count
  IO.println s!"ScalarWitness replay checked 10 reports and rejected {count} compiler layout changes"
