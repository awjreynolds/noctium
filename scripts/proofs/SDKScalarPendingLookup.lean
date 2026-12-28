import proofs.SDKScalarPendingLookup

open Lean Noctium Noctium.Witness.Semantics Noctium.SDKScalarRecording
open Noctium.SDKScalarPendingLookup

set_option pp.fullNames true
set_option pp.funBinderTypes true

open Elab Term in
elab "pendingLookupEvidence%" : term => do
  let mut evidence := #[]
  for root in [``first_lookup_after_two_cache_reads, ``acknowledged_prefix, ``interrupted_replay,
      ``premature_completion_rejected, ``interrupted_no_frame] do
    let .thmInfo info ← getConstInfo root | throwError "expected a theorem {root}"
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"
    let proposition := (← Meta.ppExpr info.type).pretty
    evidence := evidence.push (Json.mkObj [("declaration", toJson root.toString),
      ("proposition", toJson proposition), ("axioms", toJson (axioms.map Name.toString))])
  return toExpr (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr evidence)]).compress

private def evidence : String := pendingLookupEvidence%

private def verify (x seed : Fin 256) : Except String Unit := do
  let snapshot := interrupted x seed
  let audit := snapshot.observation
  unless audit.result == .failure "cancelled" && audit.cursor == 2 &&
      audit.tape.map (·.site) == ["read-after-stage", "read-cache"] &&
      audit.tape.map (·.reply) == [.value (value 1), .value (value 1)] &&
      audit.journal == [("cache/last", value 1)] && audit.stagedState == [("cache/last", value 1)] do
    throw "interrupted snapshot does not contain exactly the two acknowledged cache replies and initial stage"
  let .error message := replayInvocation {} 4096 ctx snapshot (inputs x seed)
    | throw "interrupted snapshot replayed as the recorded run"
  unless message == differingReplay do throw s!"interrupted snapshot refused for another reason: {message}"
  let report ← Internal.runReplay {} 4096 ctx snapshot (inputs x seed)
  unless report.execution.result == .failure SDKScalarRefusal.exhausted &&
      report.execution.cursor == 2 && report.execution.tape == audit.tape &&
      report.execution.stagedState.isEmpty && report.execution.journal.isEmpty &&
      report.completeInputs.isEmpty && (SDKScalarElaborationJoin.frame? x seed report).isNone do
    throw "interrupted tape did not exhaust at the lookup without supplying a circuit frame"
  let premature := {snapshot with observation := {audit with result := .success (value x)}}
  match replayInvocation {} 4096 ctx premature (inputs x seed) with
  | .error "successful source execution did not consume every native witness binding" => pure ()
  | _ => throw "two cache replies passed as a complete witness"
  let provider (lookup : WitnessReply) : Provider := fun req =>
    if req.stagedState != [("cache/last", value 1)] then
      .failure "missing initial stage"
    else if req.name == "cache" && req.privateKey == some "cache/last" && req.arguments.isEmpty then
      .value (value 1)
    else if req.name == "lookup" && req.privateKey.isNone && req.arguments == [value seed] then
      lookup
    else .failure "unexpected provider request"
  let refused ← SDKScalarElaborationJoin.replay (provider (.failure "cancelled")) x seed
  unless refused.execution.result == .failure "cancelled" &&
      refused.execution.cursor == 3 &&
      refused.execution.tape.take 2 == audit.tape &&
      (refused.execution.tape[2]?.map (·.reply)) == some (.failure "cancelled") do
    throw "terminal provider refusal was indistinguishable from a missing lookup reply"
  let complete ← SDKScalarElaborationJoin.replay (provider (.value (value x))) x seed
  unless complete.execution.cursor == 5 && (SDKScalarElaborationJoin.frame? x seed complete).isSome do
    throw "five valid replies did not supply a circuit frame"

private def verifyCases : IO Unit := do
  unless SDKScalarReplay.checked do
    throw (IO.userError "changed ScalarWitness admission, erasure, or call layout")
  for (x, seed) in ([(0, 255), (1, 1), (14, 7), (255, 0)] : List (Fin 256 × Fin 256)) do
    IO.ofExcept (verify x seed)
  IO.println "ScalarWitness pending lookup checked 5 theorems and 4 cases each of interruption, premature completion, provider refusal and success."

def main (args : List String) : IO Unit := do
  match args with
  | ["--report"] => IO.println evidence
  | [] => verifyCases
  | [dir] =>
    let file := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.witness.control.json"
    let control ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    unless SDKScalarControl.checked control do
      throw (IO.userError "changed ScalarWitness control schedule")
    verifyCases
  | _ => throw (IO.userError "expected an artifact directory or --report")
