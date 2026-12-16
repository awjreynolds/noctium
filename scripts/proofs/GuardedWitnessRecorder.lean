import Noctium.Witness.Semantics
import proofs.GuardedWitnessControl

namespace Noctium.GuardedWitnessRecorder

open Lean Witness.Semantics Verification.NativeRelation

private def ctx : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unexpected Poseidon request"
}

private def grants : HostGrants := {
  providers := guardedWitnessProgram.witnesses.map fun w =>
    ⟨w.name, w.operation, w.capability, w.privateKey⟩
  stateWrites := [("private", "guarded/last")]
}

private def native (n : Nat) : RuntimeValue := .scalar (.native n)

private def checkCase (control : Json) (choice : _root_.Bool) (x amount tail : Scalar) :
    Except String Unit := do
  let some (events, completed) := GuardedWitnessControl.run control choice x amount tail
    | throw "unmatched control"
  let ty := Types.CompositeType.structure "GuardedWitness.Empty"
  let .ok empty := Types.compileType guardedWitnessProgram.composites ty
    | throw "invalid empty structure"
  let provider : Provider := fun req =>
    let last := req.name == "tail"
    let writes := if last then [("guarded/last", native x.val)] else []
    let args := if last then [native x.val] else []
    if req.stagedState != writes || req.arguments != args then .failure "unexpected provider view"
    else match req.name with
      | "flag" => .value (.scalar (.bool choice))
      | "yesAmount" | "noAmount" => .value (native amount.val)
      | "unit" => .value .unit
      | "empty" => .value (.aggregate ty empty.fingerprint [])
      | "tail" => .value (native tail.val)
      | _ => .failure "unexpected provider"
  let inputs := [("expected", native x.val)]
  let recorded ← recordInvocation {} 4096 ctx guardedWitnessProgram "claim" inputs [] grants provider
  let obs := recorded.observation
  unless obs.tape.map (·.name) == events.map Prod.fst && obs.cursor == events.length do
    throw s!"provider order mismatch: {repr obs}"
  let writes := (events.filterMap Prod.snd).map fun v => ("guarded/last", native v.val)
  unless obs.journal == writes && obs.stagedState == writes do throw "source journal mismatch"
  let expected := match completed with
    | some (v, _) => ExecutionResult.success (native v.val)
    | none => ExecutionResult.failure "helper assertion failed"
  unless obs.result == expected do throw s!"source result mismatch: {repr obs.result}"
  let report ← replayInvocation {} 4096 ctx recorded inputs
  unless report.matchesRecordedSource && report.execution.journal.isEmpty &&
      report.execution.result == expected do throw "erased replay mismatch"
  let explicit ← recordInvocationWithCapabilities Capabilities.crypto {} 4096 ctx
    guardedWitnessProgram "claim" inputs [] grants provider
  let alternate ← replayInvocationWithCapabilities Capabilities.crypto {} 4096 ctx explicit inputs
  unless alternate.matchesRecordedSource && alternate.execution.tape == obs.tape &&
      alternate.execution.journal.isEmpty && alternate.execution.result == expected &&
      alternate.completeInputs.map (·.value) == report.completeInputs.map (·.value) do
    throw "explicit capability replay mismatch"
  if completed.isNone && !report.completeInputs.isEmpty then throw "failed tape yielded inputs"
  if let some (_, fields) := completed then
    let flagCall :: more := obs.tape | throw "missing flag"
    let flipped := {flagCall with reply := .value (.scalar (.bool (!choice)))}
    let second :: rest := more | throw "missing selected call"
    let wrongOrdinal := flagCall :: {second with ordinal := 4} :: rest
    for tape in [flipped :: more, wrongOrdinal, obs.tape.dropLast, obs.tape ++ [flagCall]] do
      let wrong := {recorded with observation := {obs with tape}}
      if (replayInvocation {} 4096 ctx wrong inputs).isOk then
        throw "accepted switched branch, missing tail or excess event"
    let failed ← recordInvocation {} 4096 ctx guardedWitnessProgram "claim" inputs [] grants
      (fun req => if req.name == second.name then .failure "unavailable" else provider req)
    let prefixReport ← replayInvocation {} 4096 ctx failed inputs
    unless prefixReport.matchesRecordedSource && prefixReport.execution.cursor == 2 &&
        prefixReport.execution.result == .failure "unavailable" &&
        prefixReport.completeInputs.isEmpty do throw "terminal failure replay mismatch"
    let appended := {failed.observation with tape := failed.observation.tape ++ rest}
    if (replayInvocation {} 4096 ctx {failed with observation := appended} inputs).isOk then
      throw "accepted calls after terminal provider failure"
    let flag := RuntimeValue.scalar (.bool choice)
    let values := native x.val :: flag :: (fields.drop 1).map fun v => native v.val
    unless report.completeInputs.map (·.name) ==
        ["expected", "$helper1", "$helper4", "$helper9", "$helper12", "$helper16"] &&
        report.completeInputs.map (·.value) == values do
      throw s!"private slots mismatch: {repr (report.completeInputs.map (·.value))}"

-- Early returns inside an arm require separate continuation semantics.
#guard !nativeEligibleBody 64 [.branch (.bool Bool.true) [.return none] []]
#guard !nativeEligibleBody 64 [.branch (.bool Bool.false) [] [.branch (.bool Bool.true) [] [.return none]]]
#guard !nativeEligibleBody 64 [.branch (.bool Bool.false) [.evaluate .opaqueStringEmpty] []]

/-- An outer private flag gates a second flag. After both scopes the
continuation sees the original input, even when a selected arm shadows it. -/
private def nested : Except String Unit := do
  let [decl] := guardedWitnessProgram.declarations | throw "missing claim declaration"
  let body : List Helpers.Statement := [
    .bind "outer" (.scalar .bool) (.witnessCall "outer" "flag" []),
    .branch (.disclose {} (.ref "outer")) [
      .bind "inner" (.scalar .bool) (.witnessCall "inner" "secondFlag" []),
      .branch (.disclose {} (.ref "inner")) [
        .bind "expected" (.scalar .native) (.witnessCall "local" "yesAmount" []),
        .assert (.eq (.ref "expected") (.native 11))] []] [],
    .return (some (.ref "expected"))]
  let some flag := guardedWitnessProgram.witnesses.find? (·.name == "flag")
    | throw "missing flag"
  let extra := {flag with name := "secondFlag", operation := "noctium.inner.v1"}
  let program := {guardedWitnessProgram with
    declarations := [{decl with body}]
    witnesses := extra :: guardedWitnessProgram.witnesses}
  let nestedGrants := {grants with
    providers := ⟨extra.name, extra.operation, extra.capability, extra.privateKey⟩ :: grants.providers}
  let inputs := [("expected", native 7)]
  for outer in [Bool.false, Bool.true] do
    for inner in [Bool.false, Bool.true] do
      let provider : Provider := fun req =>
        match req.name with
        | "flag" => .value (.scalar (.bool outer))
        | "secondFlag" => .value (.scalar (.bool inner))
        | "yesAmount" => .value (native 11)
        | _ => .failure "unexpected provider"
      let observed ← recordInvocation {} 4096 ctx program "claim" inputs [] nestedGrants provider
      let report ← replayInvocation {} 4096 ctx observed inputs
      let expectedSites := if !outer then ["outer"]
        else if inner then ["outer", "inner", "local"] else ["outer", "inner"]
      let expectedValues := [native 7, .scalar (.bool outer), .scalar (.bool (outer && inner)),
        native (if outer && inner then 11 else 0)]
      unless report.completeInputs.map (·.value) == expectedValues do
        throw "nested inactive slots mismatch"
      unless report.matchesRecordedSource && report.execution.result == .success (native 7) &&
          report.execution.tape.map (·.site) == expectedSites do throw "nested scope mismatch"

def check (control : Json) : Except String Unit := do
  nested
  for choice in [Bool.true, Bool.false] do
    for x in [0, 7, Field.modulus - 1] do
      checkCase control choice (scalar x) (scalar x) (scalar x)
    for y in [6, 8] do
      checkCase control choice (scalar 7) (scalar y) (scalar 7)
      checkCase control choice (scalar 7) (scalar 7) (scalar y)

end Noctium.GuardedWitnessRecorder
