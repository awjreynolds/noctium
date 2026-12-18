import proofs.SDKPairWitnessControl
import proofs.SDKPairProvider
import Noctium.Witness.Semantics

open Lean Noctium Noctium.SDKPairWitnessVerification Noctium.SDKPairWitnessControl
open Noctium.Witness.Semantics

run_cmd do
  let env ← getEnv
  for root in [``callback_fields, ``successful, ``refused, ``status_iff, ``source_iff,
      ``provider_iff, ``flag_visible] do
    unless (env.find? root).any (·.isTheorem) do throwError "missing control theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

private def grants : HostGrants :=
  {providers := [⟨"pair", "noctium.pair.v1", "pair", none⟩],
   stateWrites := [("private", "cache/last")]}

private def aggregate (value : Fields) : Except String RuntimeValue := do
  let layout ← (Types.compileType TypedWitness.pairProgram.composites TypedWitness.pairType).mapError
    (·.message)
  pure (.aggregate TypedWitness.pairType layout.fingerprint [value.1.val, value.2.toNat])

private def inputs (r : Request) : List (String × RuntimeValue) :=
  [("expected", .scalar (.uint 255 r.expected.val)),
   ("request.amount", .scalar (.native r.request.amount.val)),
   ("request.okay", .scalar (.native r.request.okay.toNat))]

/-- Run the actual helper evaluator and then replay its erased program with
the frozen callback. Compare the model before and after stage erasure. -/
private def exercise (r : Request) : Except String Unit := do
  let observed := interpret r
  let arg ← aggregate observed.request
  let answer ← aggregate observed.reply
  let provider : Provider := fun q =>
    if q.name == "pair" && q.operation == "noctium.pair.v1" && q.capability == "pair" &&
       q.privateKey.isNone && q.stagedState.isEmpty && q.arguments == [arg] then
      .value answer
    else .failure "unexpected callback"
  let recorded ← recordInvocation {} 4096 context TypedWitness.pairProgram "pair"
    (inputs r) [] grants provider
  let event : WitnessInvocation := {
    ordinal := 0, site := "fetch-pair", name := "pair", path := [⟨0, 1⟩, ⟨0, 0⟩],
    operation := "noctium.pair.v1", capability := "pair", privateKey := none,
    resultType := .composite TypedWitness.pairType, arguments := [arg], reply := .value answer}
  let trace := recorded.observation
  unless trace.tape == [event] && trace.cursor == 1 do throw "changed callback or response"
  let writes := observed.writes.map fun (key, amount) => (key, RuntimeValue.scalar (.uint 255 amount.val))
  unless trace.journal == writes && trace.stagedState == writes do throw "wrong invocation stage"
  let replay ← replayInvocation {} 4096 context recorded (inputs r)
  unless replay.matchesRecordedSource && replay.execution.journal.isEmpty &&
      replay.execution.stagedState.isEmpty do throw "stage survived erased replay or callback changed"
  match observed.disclosed with
  | some disclosed =>
    let expected := inputs r ++ [("$helper7", .scalar (.native r.answer.amount.val)),
      ("$helper8", .scalar (.native r.answer.okay.toNat))]
    unless trace.result == .success (← aggregate disclosed) &&
        replay.completeInputs.map (fun i => (i.name, i.value)) == expected do
      throw "wrong disclosed result or response fields"
  | none =>
    unless trace.result == .failure "helper assertion failed" && replay.completeInputs.isEmpty do
      throw "failed reply exposed a result or complete input map"

/-- Host refusals outside the model's authorized, well-typed reply domain.
An erased replay cannot establish permission for the private write. -/
private def hostRefusals : Except String Unit := do
  let r : Request := ⟨7, ⟨0, Bool.false⟩, ⟨7, Bool.true⟩⟩
  let valid := WitnessReply.value (← aggregate (fields r.answer))
  for (permissions, reply, calls, message) in [
      ({grants with providers := []}, valid, 0, "host provider capability was not granted"),
      (grants, .failure "unavailable", 1, "unavailable"),
      (grants, .value .unit, 1, "host provider returned a value outside its declared type"),
      ({grants with stateWrites := []}, valid, 1, "host private-state write capability was not granted")] do
    let recorded ← recordInvocation {} 4096 context TypedWitness.pairProgram "pair"
      (inputs r) [] permissions (fun _ => reply)
    let trace := recorded.observation
    unless trace.result == .failure message && trace.cursor == calls && trace.tape.length == calls &&
        trace.journal.isEmpty && trace.stagedState.isEmpty do throw s!"unexpected outcome for {message}"

private def controls (control : Json) (text : String) (call : Json) : Except String Unit := do
  unless checked control text call do throw "control differs from the Lean pair program"
  let functions ← control.getObjValAs? (Array Json) "functions"
  let claim := functions[1]!
  let body ← claim.getObjValAs? (Array Json) "body"
  let changedStage := body[3]!.setObjVal! "key" (toJson "cache/other")
  for altered in [body.eraseIdx! 1, body.eraseIdx! 2, body.eraseIdx! 3,
      body.swapIfInBounds 2 3, body.set! 3 changedStage] do
    let changed := functions.set! 1 (claim.setObjVal! "body" (.arr altered))
    if checked (control.setObjVal! "functions" (.arr changed)) text call then
      throw "accepted changed assertion or stage"
  let binding ← Json.parse text
  let calls ← binding.getObjValAs? (Array Json) "calls"
  let inputs ← binding.getObjValAs? (Array Json) "inputBindings"
  let crossed := inputs[1]!.setObjVal! "inputs" (json% ["request.okay","request.amount"])
  let swapped := calls[0]!.setObjVal! "inputs" (json% ["$helper8","$helper7"])
  for altered in [binding.setObjVal! "inputBindings" (.arr (inputs.set! 1 crossed)),
      binding.setObjVal! "calls" (.arr #[swapped]), binding.setObjVal! "signatures" (.arr #[])] do
    let changed := altered.compress ++ "\n"
    if checked (control.setObjVal! "binding" (.str changed)) changed call then
      throw "accepted crossed callback metadata"

/-- Emit only synthetic values after comparing both executions with the
typed observation. The Rust controls consume three replies per request. -/
private def vectors : IO Unit := do
  let pair := fun (p : Fields) => SDKPairABI.encodePair ⟨p.1, p.2⟩
  for n in [:256] do
    for flag in [Bool.false, Bool.true] do
      let mut row := #[]
      for answer in [Pair.mk 14 Bool.true, Pair.mk 13 Bool.true, Pair.mk 14 Bool.false] do
        let r : Request := ⟨14, ⟨Fin.ofNat 256 n, flag⟩, answer⟩
        IO.ofExcept (exercise r)
        let input := SDKPairABI.encodeRequest r.request
        let some seen := SDKPairProvider.observeDecoded TypedWitness.pairProgram
            (SDKPairABI.encodePublic r.expected) input SDKPairABI.pairRoute input
            (SDKPairABI.encodePair r.answer)
          | throw (IO.userError "provider schedule rejected a typed frame")
        unless seen == interpret r do throw (IO.userError "provider schedule changed")
        let writes := Json.mkObj (seen.writes.map fun (key, amount) =>
          (key, toJson (toString amount.val)))
        row := row.push (Json.mkObj [("request", pair seen.request), ("reply", pair seen.reply),
          ("success", toJson seen.disclosed.isSome), ("writes", writes)])
      IO.println (Json.arr row).compress

def main (args : List String) : IO Unit := do
  if args == ["--vectors"] then return ← vectors
  let [dir] := args | throw (IO.userError "expected SDK artifact directory or --vectors")
  for root in [dir, "runtime/tests/fixtures/witness/321"] do
    let readFile := fun suffix => IO.FS.readFile (System.FilePath.mk root /
      ("TypedWitness.PairWitness.claim." ++ suffix))
    let control ← IO.ofExcept (Json.parse (← readFile "witness.control.json"))
    let call ← IO.ofExcept (Json.parse (← readFile "zkir"))
    IO.ofExcept (controls control (← readFile "witness.json") call)
  IO.ofExcept hostRefusals
  -- Same request and response fields as the fresh Rust witness checker.
  for answer in [Pair.mk 14 Bool.true, Pair.mk 13 Bool.true, Pair.mk 14 Bool.false] do
    IO.ofExcept (exercise ⟨14, ⟨7, Bool.true⟩, answer⟩)
  for expected in [0, 7, 255] do
    for request in [Pair.mk 0 Bool.false, Pair.mk 255 Bool.true] do
      let other : Fin 256 := if expected = 0 then 1 else 0
      for amount in [expected, other] do
        for flag in [Bool.false, Bool.true] do
          IO.ofExcept (exercise ⟨expected, request, ⟨amount, flag⟩⟩)
  IO.println "PairWitness.claim checked 7 theorems, 27 recorded calls and replays, 4 host refusals and 8 changes per control fixture."
