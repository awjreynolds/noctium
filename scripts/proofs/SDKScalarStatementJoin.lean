import proofs.SDKScalarStatementJoin

open Lean Noctium Noctium.Verification Noctium.Verification.NativeRelation
open Noctium.SDKScalarStatement Noctium.SDKScalarStatementJoin
open Noctium.SDKScalarVerification (embed ledger)
open Noctium.SDKScalarRecording (oracle value)

run_cmd do
  let env ← getEnv
  for root in [``tape_exact, ``tape_iff, ``transcript_ok, ``linked_iff, ``decoded_iff, ``seed_scope] do
    unless (env.find? root).any (·.isTheorem) do throwError "missing statement join theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

-- Same synthetic diagnostic header as SDKScalarStatement.lean. No live secrets.
private def header : ImpactCallStatement.Header :=
  ⟨zero, ⟨9620025776880078320084866401708960911381310259544672466178048295274965038202,
    by decide⟩⟩

private def decimals (xs : List Scalar) := xs.map fun n => toString n.val

private def exercise (plan : Json) (x seed old : Fin 256) : Except String Transcript := do
  let p := oracle x
  let some privateValues := recordedTape p x seed | throw "recorder or slot projection failed"
  let some (out, after) := SDKScalarElaborationJoin.evaluate p x seed old | throw "quoted entry failed"
  unless out == [("result", .uint 255 x.val)] && after == ledger x do throw "wrong public result or cell"
  let some ops := ImpactPlanAgreement.evaluatePlan 2 SDKScalarImpact.context
      (SDKScalarImpact.environment (embed x) (embed x)) plan | throw "Impact evaluation failed"
  let some successor := NativeState.run ops (SDKScalarImpact.initial (embed old)) | throw "Impact execution failed"
  unless successor == SDKScalarImpact.successor (embed x) do throw "different successor"
  let publicValues := (ops.map ImpactStatementScalar.opFields).flatten
  let t : Transcript := ⟨privateValues, successor.reads.map NativeState.Cell.value, publicValues,
    [header.bindingInput, header.communicationsCommitment] ++ publicValues⟩
  unless linked p x seed header (embed x) (embed x) t do throw "unlinked processor transcript"
  let wrong := embed (x + 1)
  if linked p x seed header wrong (embed x) t || linked p x seed header (embed x) wrong t then
    throw "crossed plan input or write"
  let badCache : Witness.Semantics.Provider := fun _ => .value (value 0)
  if linked badCache x seed header (embed x) (embed x) t ||
      linked (oracle (x + 1)) x seed header (embed x) (embed x) t then
    throw "refused source accepted a valid processor transcript"
  return t

private def compareCase (row : Json) (x seed old : Fin 256) (t : Transcript) : Except String Unit := do
  for (key, wanted) in [("expected", toJson (toString x.val)), ("seed", toJson (toString seed.val)),
      ("old", toJson (toString old.val)), ("total", toJson [toString x.val]),
      ("privateTape", toJson (decimals t.privateTape)), ("publicOutputs", toJson (decimals t.publicOutputs)),
      ("publicInputs", toJson (decimals t.publicInputs)), ("bindingInput", toJson (toString header.bindingInput.val)),
      ("commitment", toJson (toString header.communicationsCommitment.val))] do
    unless (← row.getObjVal? key) == wanted do throw s!"Rust mismatch for {key}"

private def alternateSeeds (t : Transcript) : Except String Unit := do
  for i in [:256] do
    let alternate := {t with privateTape := t.privateTape.set 0 (scalar i)}
    unless checkTranscript header (scalar 14) (scalar 14) (scalar 14) alternate do
      throw "processor refused an in-range seed"
    unless linked (oracle 14) 14 7 header (scalar 14) (scalar 14) alternate == (i == 7) do
      throw "private tape not bound to recorded seed"

private def load (path : System.FilePath) (pin : String) : IO Json := do
  let bytes ← IO.FS.readBinFile path
  unless EntryPointHash.sha256Hex bytes == pin do throw (IO.userError "changed comparison input")
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8")
  IO.ofExcept (Json.parse text)

def main (args : List String) : IO Unit := do
  let (dir, fixture) ← match args with
    | [dir] => pure (dir, none)
    | [dir, "--fixture", file] => do
      let data ← load file "082d69a9fb80a63b2f6646c2e8520c8668a100196cef91f2ac2d665c468c3c23"
      pure (dir, some data)
    | _ => throw (IO.userError "expected SDK artifact directory [--fixture PATH]")
  let path := fun suffix => System.FilePath.mk dir / ("TypedWitness.ScalarWitness.claim." ++ suffix)
  let plan ← load (path "impact.json") "7ff9ef2745646e2ca3cee0ffefc2beb7bdc0a1a4a24a2de2f7ee41df150e7bf2"
  let call ← load (path "zkir") "2633a900cefbc639c58b1fea4b8b003c145f637854543239ac832c243a45a0f7"
  let control ← IO.ofExcept (Json.parse (← IO.FS.readFile (path "witness.control.json")))
  unless SDKScalarReplay.checked && SDKScalarControl.checked control && SDKScalarRelation.checked call &&
      ImpactScheduleComparison.«matches» 4 plan SDKScalarImpact.referencePlan do
    throw (IO.userError "changed admission, control, circuit or schedule")
  let cases : List (Fin 256 × Fin 256 × Fin 256) := [(0, 255, 255), (255, 0, 0), (14, 7, 19)]
  for ((x, seed, old), i) in cases.zipIdx do
    let t ← IO.ofExcept (exercise plan x seed old)
    if i == 2 then IO.ofExcept (alternateSeeds t)
    if let some data := fixture then
      IO.ofExcept do
        compareCase (← (← data.getObjVal? "cases").getArrVal? i) x seed old t
        if i == 2 && (← data.getObjVal? "proofStatement") != toJson (decimals t.statement) then
          throw "different K7 proof statement"
  if fixture.isSome then IO.println "K7 comparison matched three replay-derived tapes and the 22-field statement."
  IO.println "All 256 seed choices passed the transcript check. Only the recorded seed passed the private comparison."
