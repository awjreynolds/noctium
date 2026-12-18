import proofs.SDKScalarABI
import Noctium.TypeScriptBinding
import Noctium.Witness.Semantics

open Lean Noctium Noctium.Witness.Semantics Noctium.SDKScalarABI

run_cmd do
  let env ← getEnv
  for root in [``parse_decimal, ``parse_iff, ``parsed, ``roundtrip, ``decode_iff,
      ``source_layout, ``decoded_slots, ``accepted_of_frame, ``unique_frame] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing ScalarWitness ABI theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def grants : HostGrants := {
  providers := [
    ⟨"cache", "private_state.read.v1", "private", some "cache/last"⟩,
    ⟨"lookup", "noctium.lookup.v1", "lookup", none⟩]
  stateWrites := [("private", "cache/last")] }

private def reply (inv : WitnessInvocation) : Except String (Route × String) := do
  let args ← match inv.arguments with
    | [] => pure []
    | [.scalar (.uint 255 v)] => pure [("seed", toString v)]
    | _ => throw "unexpected provider arguments"
  let .value (.scalar (.uint 255 n)) := inv.reply | throw "unexpected reply type"
  return (⟨inv.site, inv.name, inv.operation, inv.capability, inv.privateKey, args⟩, toString n)

/-- Run the source interpreter, recompile the erased program, then bind the
frozen provider calls to the actual helper inputs. -/
private def replay (x seed : Fin 256) : Except String Frame := do
  let value := fun (n : Fin 256) => RuntimeValue.scalar (.uint 255 n.val)
  let inputs := [("expected", value x), ("seed", value seed)]
  let provider : Provider := fun req =>
    if req.name == "cache" then
      ((req.stagedState.lookup "cache/last").map WitnessReply.value).getD (.failure "no stage")
    else if req.name == "lookup" && req.arguments == [value seed] then .value (value x)
    else .failure "unexpected callback"
  let ctx := SDKScalarImpact.context
  let source ← recordInvocation {} 4096 ctx TypedWitness.scalarProgram "scalar" inputs [] grants provider
  let report ← replayInvocation {} 4096 ctx source inputs
  let frame : Frame := ⟨[("expected", decimal x)], [("seed", decimal seed)],
    ← source.observation.tape.mapM reply⟩
  let some decoded := decode frame | throw "source tape failed ABI decoding"
  let layout := SDKScalarVerification.subject.entry.circuit.inputs.map fun i =>
    (i.name, i.ty, i.visibility)
  unless report.matchesRecordedSource && report.execution.result == .success (value x) &&
      report.completeInputs.map (fun i => (i.name, i.type, i.visibility)) == layout &&
      report.completeInputs.map (·.value) == decoded.env.map (fun p => .scalar p.2) &&
      SDKScalarReconstruction.checkInputs (SDKScalarVerification.embed x)
        (SDKScalarVerification.embed x) (SDKScalarVerification.embed x) decoded.privateFields do
    throw "compiled source inputs, projected frame or native tape differ"
  return frame

private def controls (f : Frame) : Except String Unit := do
  let [a, b, c, d, e] := f.replies | throw "missing callbacks"
  for bad in [{f with publicFields := f.privateFields}, {f with privateFields := []},
      {f with privateFields := f.privateFields ++ f.privateFields},
      {f with replies := [b, a, c, d, e]}, {f with replies := [a, b, c, d]},
      {f with replies := [a, b, c, d, e, e]},
      {f with replies := [(⟨a.1.site, a.1.name, a.1.operation, a.1.capability, none, []⟩, a.2), b, c, d, e]},
      {f with replies := [a, b, ({c.1 with arguments := [("seed", "8")]}, c.2), d, e]},
      {f with replies := [a, b, c, d, ({e.1 with capability := "private"}, e.2)]}] do
    if (decode bad).isSome then throw "accepted a crossed ABI route or field layout"
  for bad in ["", "01", "-1", "+7", "1.0", "2e1", " 1", "256"] do
    if (decode {f with publicFields := [("expected", bad)]}).isSome ||
        (decode {f with privateFields := [("seed", bad)]}).isSome ||
        (decode {f with replies := [a, b, c, d, (e.1, bad)]}).isSome then
      throw "accepted a malformed projected scalar"
  -- Schema conformance does not decide the lookup assertion.
  let some wrong := decode {f with replies := [a, b, c, d, (e.1, "13")]}
    | throw "ABI rejected a canonical byte"
  if SDKScalarReconstruction.checkInputs (Verification.NativeRelation.scalar 14)
      (Verification.NativeRelation.scalar 14) (Verification.NativeRelation.scalar 14) wrong.privateFields then
    throw "accepted a wrong second lookup"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let loadArtifact := fun (suffix digest : String) => do
    let folder := if suffix == "ts" then "bindings/typescript/" else ""
    let bytes ← IO.FS.readBinFile (System.FilePath.mk dir /
      (folder ++ "TypedWitness.ScalarWitness.claim." ++ suffix))
    unless EntryPointHash.sha256Hex bytes == digest do
      throw (IO.userError s!"wrong ScalarWitness {suffix} SHA-256")
    let some text := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8")
    pure text
  let binding ← loadArtifact "witness.json" "130d5471a12610fe0b8ad73300fb4d00c6ca480835c1b28daadf9a49d0f102a5"
  let control ← loadArtifact "witness.control.json" "d3af07dc7d3c8afcba3b1685079a48760b815ecd8f34f7a1a50219d12249dfd6"
  let plan ← loadArtifact "impact.json" "7ff9ef2745646e2ca3cee0ffefc2beb7bdc0a1a4a24a2de2f7ee41df150e7bf2"
  let call ← loadArtifact "zkir" "2633a900cefbc639c58b1fea4b8b003c145f637854543239ac832c243a45a0f7"
  let ts ← loadArtifact "ts" "3cb85a333b7cf82d4fd27535d506b40fb52ef795772fcc2d9aa115983b57049d"
  IO.ofExcept do
    let parsedControl ← Json.parse control
    let parsedPlan ← Json.parse plan
    let generated ← TypeScriptBinding.generate "midnight-ledger-9-zkir-3.2.1" parsedPlan (some parsedControl)
    unless generated ++ "\n" == ts && SDKScalarControl.checked parsedControl &&
        (← parsedControl.getObjValAs? String "binding") == binding &&
        (← (← Json.parse binding).getObjVal? "nativeRelation") == (← Json.parse call) &&
        Verification.ImpactScheduleComparison.«matches» 4 parsedPlan SDKScalarImpact.referencePlan do
      throw "mismatched production binding or relation"
    discard (replay 0 255)
    discard (replay 255 0)
    controls (← replay 14 7)
  IO.println "ScalarWitness ABI checked 9 theorems, 5 artifacts, 3 source replays and 34 refusals."
