import proofs.SDKScalarElaboration

open Lean Noctium Noctium.SDKScalarElaboration Noctium.SDKScalarVerification
open Noctium.Witness.Semantics

run_cmd do
  let env ← getEnv
  for root in [``expanded, ``erased, ``arguments, ``providers, ``source_iff, ``preservation,
      ``refused, ``erased_iff] do
    unless (env.find? root).any (·.isTheorem) do throwError "missing theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
private def grants : HostGrants := {
  providers := [
    ⟨"cache", "private_state.read.v1", "private", some "cache/last"⟩,
    ⟨"lookup", "noctium.lookup.v1", "lookup", none⟩]
  stateWrites := [("private", "cache/last")] }

private def value (n : Fin 256) : RuntimeValue := .scalar (.uint 255 n.val)

private def calls := schedule.1.filterMap fun step => match step with
  | .ask path site name args => some (path, site, name, args)
  | _ => none

private def compile : Except String Circuit := do
  let compiled ← (Witness.compile TypedWitness.scalarProgram "scalar" "TypedWitness.scalarRelation").mapError
    (·.message)
  let layout := fun (c : Circuit) => c.inputs.map fun i => (i.name, i.ty, i.visibility)
  let quoted := subject.entry.circuit
  let lowered ← (Backend.Zkir.lowerCircuit quoted).mapError (·.message)
  unless compiled.circuit.name == quoted.name && layout compiled.circuit == layout quoted &&
      (← compiled.binding.getObjVal? "nativeRelation") == lowered &&
      compiled.calls.length == calls.length && calls.length == 5 do
    throw "witness compiler and quoted circuit differ"
  for call in compiled.calls, (path, site, name, _) in calls, i in [:5] do
    unless call.ordinal == i && call.site == site && call.name == name && call.path == path &&
        call.result == .scalar (.uint 255) && !call.guarded &&
        call.inputs == quoted.inputs[i + 2]?.toList.map (·.name) do throw "wrong compiler callback slot"
  return compiled.circuit

private def exercise (circuit : Circuit) (x seed : Fin 256) : Except String RecordedInvocation := do
  let inputs := [("expected", value x), ("seed", value seed)]
  let provider : Provider := fun req =>
    if req.name == "cache" then
      ((req.stagedState.lookup "cache/last").map WitnessReply.value).getD (.failure "missing stage")
    else if req.name == "lookup" && req.arguments == [value seed] then .value (value x)
    else .failure "crossed callback"
  let source ← recordInvocation {} 4096 ctx TypedWitness.scalarProgram "scalar" inputs [] grants provider
  let replay ← replayInvocation {} 4096 ctx source inputs
  let r : Request := ⟨x, seed, 1, 1, x, 1, x⟩
  let some (result, staged) := SDKScalarElaboration.run TypedWitness.scalarProgram r
    | throw "symbolic projection refused a valid reply"
  let expected := staged.map fun (_, key, n) => (key, value n)
  unless source.observation.result == .success (value result) &&
      source.observation.journal == expected && source.observation.stagedState == [("cache/last", value x)] &&
      source.observation.tape.length == calls.length &&
      replay.execution.journal.isEmpty && replay.execution.stagedState.isEmpty &&
      replay.completeInputs.map (fun i => (i.name, i.value)) == r.env.map (fun p => (p.1, .scalar p.2)) do
    throw "recorded source, private stages or erased replay disagree"
  for event in source.observation.tape, (path, site, name, args) in calls do
    unless event.path == path && event.site == site && event.name == name &&
        event.arguments == args.map (fun a => value (a.value r)) do throw "different source call"
  let .ok outputs := circuit.run ctx r.env | throw "compiled circuit refused"
  let .ok (returned, after) := subject.entry.run ctx r.env (ledger 17) | throw "quoted entry refused"
  unless outputs == returned && returned == [("result", .uint 255 result.val)] &&
      after == ledger result do throw "changed result or write"
  return source

/-- Equal requests necessarily receive equal answers from a pure Provider.
Alter individual frozen entries to test the five independent circuit slots. -/
private def changedReplies (circuit : Circuit) (source : RecordedInvocation) : Except String Unit := do
  let good : Request := ⟨14, 7, 1, 1, 14, 1, 14⟩
  let bad := [{good with staged := 0}, {good with firstRead := 0}, {good with firstLookup := 0},
    {good with secondRead := 0}, {good with secondLookup := 0}]
  let obs := source.observation
  for r in bad, i in [:5] do
    let some event := obs.tape[i]? | throw "missing frozen callback"
    let changed := obs.tape.set i {event with reply := .value (value 0)}
    let frozen := {source with observation := {obs with tape := changed}}
    let .error message := replayInvocation {} 4096 ctx frozen source.originalInputs
      | throw "altered reply passed as the recorded run"
    unless message == differingReplay do throw s!"altered reply refused for another reason: {message}"
    let replay ← Internal.runReplay {} 4096 ctx frozen source.originalInputs
    unless replay.completeInputs.map (·.value) ==
        r.env.map (fun p => .scalar p.2) do throw "wrong altered replay slot"
    let .failure _ := replay.execution.result | throw "altered erased program succeeded"
    let .error "helper assertion failed" := circuit.run ctx r.env | throw "altered compiled circuit succeeded"
    let .error "helper assertion failed" := subject.entry.run ctx r.env (ledger 17) | throw "altered quote succeeded"
    if (SDKScalarElaboration.run TypedWitness.scalarProgram r).isSome then
      throw "altered source projection succeeded"

private def changedSource : Except String Unit := do
  let p := TypedWitness.scalarProgram
  let [fetch, claim] := p.declarations | throw "missing scalar declarations"
  let body := claim.body
  for changed in [
      body.set 3 (.bind "first" (.scalar (.uint 255)) (.call "fetch" [.ref "expected"])),
      body.set 4 (.bind "second" (.scalar (.uint 255)) (.call "fetch" [.ref "expected"])),
      body.eraseIdx 0, body.eraseIdx 2, body.eraseIdx 5, body.eraseIdx 6, body.eraseIdx 7,
      body.set 7 (.stage "private" "cache/last" (.scalar (.uint 255)) (.ref "first")),
      body.set 8 (.return (some (.ref "seed")))] do
    if extract {p with declarations := [fetch, {claim with body := changed}]} == some schedule then
      throw "accepted changed claim body"
  for changed in [fetch.body.eraseIdx 1,
      fetch.body.set 2 (.return (some (.witnessCall "fetch-value" "lookup" [])))] do
    if extract {p with declarations := [{fetch with body := changed}, claim]} == some schedule then
      throw "accepted changed fetch body"

def main : IO Unit := do
  IO.ofExcept do
    let circuit ← compile
    discard (exercise circuit 0 255)
    discard (exercise circuit 255 0)
    changedReplies circuit (← exercise circuit 14 7)
    changedSource
  IO.println "ScalarWitness elaboration checked 8 theorems, 3 source replays, 5 reply faults and 11 body changes"
