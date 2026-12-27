import proofs.SDKScalarImpact
import proofs.SDKScalarControl

open Lean Noctium.SDKScalarControl

run_cmd do
  for root in [``success_iff, ``provider_trace_arguments, ``successful_observation, ``provider_iff,
      ``writes_iff, ``successful_journal_is_latest_stage, ``staged_reads_are_overlay,
      ``accepted_reads_finish_provider_trace, ``first_read_rejected_keeps_stage,
      ``second_read_rejected_keeps_stage, ``third_read_rejected_keeps_stage,
      ``lookup_assertion_failure_drops_writes, ``native_completion] do
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def replace (obj : Json) (key : String) (value : Json) : Except String Json := do
  discard (obj.getObjVal? key)
  pure (.obj ((← obj.getObj?).insert key value))

private def verify (control : Json) (text : String) (call : Json) : Except String Unit := do
  unless checked control do throw "unexpected control program"
  unless (← control.getObjValAs? String "binding") == text do throw "different witness binding bytes"
  let binding ← Json.parse text
  unless (← binding.getObjVal? "nativeRelation") == call do throw "different embedded relation"
  let functions ← control.getObjValAs? (Array Json) "functions"
  let some claim := functions[1]? | throw "missing claim"
  let body ← claim.getObjValAs? (Array Json) "body"
  for altered in [body.eraseIdx! 2, body.swapIfInBounds 0 1, body.eraseIdx! 7] do
    let changed ← replace claim "body" (.arr altered)
    if checked (← replace control "functions" (.arr (functions.set! 1 changed))) then
      throw "accepted changed stage or read assertion"
  let calls ← binding.getObjValAs? (Array Json) "calls"
  let some second := calls[4]? | throw "missing second lookup"
  let crossed ← replace second "inputs" (json% ["$helper9"])
  for altered in [calls.swapIfInBounds 2 4, calls.eraseIdx! 1, calls.set! 4 crossed] do
    let changed ← replace binding "calls" (.arr altered)
    if checked (← replace control "binding" (.str changed.compress)) then
      throw "accepted changed callback routes"
  let some fetch := functions[0]? | throw "missing fetch"
  let helper ← fetch.getObjValAs? (Array Json) "body"
  let some ret := helper[2]? | throw "missing lookup"
  let changed ← replace (← ret.getObjVal? "value") "arguments" (json% [])
  let changedFetch ← replace fetch "body" (.arr (helper.set! 2 (← replace ret "value" changed)))
  if checked (← replace control "functions" (.arr (functions.set! 0 changedFetch))) then
    throw "accepted missing seed argument"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let planPath := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.impact.json"
  let rawPlan ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile planPath))
  unless Noctium.SDKScalarImpact.matchesPlan rawPlan do
    throw (IO.userError "unexpected ScalarWitness plan")
  let read := fun suffix => IO.FS.readFile (System.FilePath.mk dir /
    ("TypedWitness.ScalarWitness.claim." ++ suffix))
  let control ← IO.ofExcept (Json.parse (← read "witness.control.json"))
  let call ← IO.ofExcept (Json.parse (← read "zkir"))
  IO.ofExcept (verify control (← read "witness.json") call)
  IO.println "ScalarWitness.claim matched five requests and two stages. Rejected seven control changes."
