import proofs.SDKScalarRecording

open Lean Noctium Noctium.Witness.Semantics Noctium.SDKScalarRecording

run_cmd do
  let env ← getEnv
  for root in [``recorded, ``projection, ``successful, ``realizable, ``replayed] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing ScalarWitness recording theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def exercise (x seed : Fin 256) : Except String RecordedInvocation := do
  -- Reject unexpected requests, including a missing or stale staged cache.
  let provider : Provider := fun req =>
    let wanted := if req.name == "cache" then cacheRequest else lookupRequest seed
    if req.name == wanted.name && req.operation == wanted.operation &&
        req.capability == wanted.capability && req.privateKey == wanted.privateKey &&
        req.stagedState == wanted.stagedState && req.arguments == wanted.arguments then
      oracle x req
    else .failure "crossed request"
  let inv ← recordInvocation {} 4096 ctx TypedWitness.scalarProgram "scalar" (inputs x seed) [] grants provider
  let obs := inv.observation
  let expected := observation x seed
  unless obs.result == expected.result && obs.cursor == 5 && obs.tape == expected.tape &&
      obs.journal == expected.journal && obs.stagedState == expected.stagedState do
    throw "recorded scalar execution disagrees with the theorem"
  let report ← replayInvocation {} 4096 ctx inv inv.originalInputs
  unless report.execution.tape == obs.tape &&
      report.execution.result == obs.result && report.execution.cursor == obs.cursor &&
      report.execution.journal.isEmpty && report.execution.stagedState.isEmpty &&
      report.completeInputs.map (fun i => (i.name, i.value)) ==
        (request x seed).env.map (fun pair => (pair.1, .scalar pair.2)) do
    throw "erased replay or complete input map differs"
  return inv

private def rejectCrossed (inv : RecordedInvocation) : Except String Unit := do
  let obs := inv.observation
  let original ← replayInvocation {} 4096 ctx inv inv.originalInputs
  for e in obs.tape do
    for changed in [{e with ordinal := e.ordinal + 1}, {e with path := []}, {e with site := "other"},
        {e with name := "other"}, {e with operation := "other"}, {e with capability := "other"},
        {e with privateKey := some "other"}, {e with resultType := .unit}] do
      let modified := {inv with observation := {obs with tape := obs.tape.set e.ordinal changed}}
      let .error "witness tape does not match the compiler call binding" :=
        replayInvocation {} 4096 ctx modified inv.originalInputs |
        throw "accepted crossed callback identity"
    if e.name == "lookup" then
      -- A different canonical seed still passes type checks. Erased evaluation
      -- must refuse the recorded call when comparing its computed arguments.
      let changed := {e with arguments := [value 8]}
      let modified := {inv with observation := {obs with tape := obs.tape.set e.ordinal changed}}
      let .error message := replayInvocation {} 4096 ctx modified inv.originalInputs
        | throw "matched a crossed lookup argument"
      unless message == differingReplay do throw s!"crossed lookup refused for another reason: {message}"
      let report ← Internal.runReplay {} 4096 ctx modified inv.originalInputs
      let .failure _ := report.execution.result | throw "accepted a crossed lookup argument"
      -- The original success binds all seven slots before erased evaluation
      -- checks the lookup argument. A complete input map alone proves no match.
      unless report.completeInputs.length == 7 && report.completeInputs == original.completeInputs do
        throw "crossed lookup changed the bound inputs"

private def rejected (p : Provider) (cursor : Nat) : Except String Unit := do
  let inv ← recordInvocation {} 4096 ctx TypedWitness.scalarProgram "scalar" (inputs 14 7) [] grants p
  let obs := inv.observation
  let .failure _ := obs.result | throw "accepted wrong provider answer"
  unless obs.cursor == cursor && obs.tape.length == cursor &&
      obs.journal == [("cache/last", value 1)] && obs.stagedState == obs.journal do
    throw "wrong provider failure prefix"

def main : IO Unit := do
  IO.ofExcept do
    unless ready && (Helpers.syntacticPreflight {} (Witness.eraseProgram TypedWitness.scalarProgram)).isOk do
      throw "ScalarWitness compiler or erased preflight failed"
    for x in [0, 1, 255] do
      for seed in [0, 1, 255] do
        discard (exercise x seed)
    rejectCrossed (← exercise 14 7)
    rejected (fun _ => .value (value 0)) 0
    rejected (oracle 13) 5
  IO.println "ScalarWitness recording checked 10 executions, 42 crossed events and two provider failures"
