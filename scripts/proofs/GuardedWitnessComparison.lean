import tests.GuardedWitness
import Noctium.Compiler
import scripts.proofs.GuardedWitnessRecorder
import proofs.GuardedWitnessJournal

/-! The two production rewrite modes are a no-op relative to one another
for this operation. Recompute all four products from the imported source.
Check the shared relation, ledger schedule and provider paths independently.
Host persistence remains outside the certificate. -/
namespace Noctium.GuardedWitnessComparison

open Lean Backend

section
open scoped Noctium

-- Both spellings expose the same circuit apart from the declaration name.
noctium_witness_circuit defaultClaim from guardedWitnessProgram entry "claim"

example : {defaultClaim with name := guardedWitnessValues.name} = guardedWitnessValues := by
  with_unfolding_all rfl

/-- error: expected 'checkedCircuit' after 'expose' -/
#guard_msgs in
noctium_witness_circuit badClaim from guardedWitnessProgram entry "claim" expose other

end

structure Files where
  relation : Array UInt8
  impact : Array UInt8
  binding : Array UInt8
  control : Array UInt8
  deriving DecidableEq

def claimEntry : Entrypoint := GuardedWitnessSource.claim

theorem selected : GuardedWitness.entrypoints = [claimEntry] ∧ claimEntry.name = "claim" ∧
    claimEntry.circuit = guardedWitnessValues := ⟨rfl, rfl, rfl⟩

private def bytes (content : String) := (content ++ "\n").toUTF8.data

/-- Reproduce the ledger-only lowering and the host binding to this ledger call,
including the distinction between compressed and pretty-printed JSON. -/
def emitted (mode : Zkir.Rewrites) : Option Files := do
  let ep := Passes.pruneEntrypoint claimEntry
  let profile := TargetProfile.current
  let (plan, relation) ← (Zkir.lowerPrunedEntrypoint GuardedWitness.state ep mode).toOption
  let impact ← (Compiler.nativePlanJsonChecked profile `GuardedWitness GuardedWitness.state
    GuardedWitness.constructor ep plan Bool.false).toOption
  let compiled ← (Witness.compile guardedWitnessProgram "claim" "guardedWitnessValues"
    "" mode).toOption
  let bound ← (Witness.bindEntrypoint compiled relation "GuardedWitness" ep.name
    "GuardedWitness.claim.zkir" profile.name
    ((plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)).flatMap (·.bindings))
    ep.callInputs).toOption
  pure ⟨bytes relation.pretty, bytes impact.compress, bytes bound.binding.compress,
    bytes bound.plan.pretty⟩

private def parse (raw : Array UInt8) : Except String Json := do
  let some content := String.fromUTF8? ⟨raw⟩ | throw "invalid UTF-8"
  Json.parse content

def operation (files : Files) : _root_.Bool :=
  match parse files.impact, parse files.relation, parse files.control with
  | .ok raw, .ok call, .ok control =>
      GuardedWitnessImpact.planHeader raw &&
      Verification.ImpactScheduleComparison.«matches» 4 raw GuardedWitnessImpact.referencePlan &&
      GuardedWitnessRelation.checked call && GuardedWitnessControl.checked control
  | _, _, _ => Bool.false

def check (baseline optimized : Files) : _root_.Bool :=
  operation baseline && decide (emitted .rangeAndAssertions = some baseline ∧
    emitted .includingComparisons = some optimized ∧ baseline = optimized)

#guard match emitted .rangeAndAssertions, emitted .includingComparisons with
  | some baseline, some optimized => check baseline optimized
  | _, _ => Bool.false

theorem check_sound {baseline optimized : Files} (ok : check baseline optimized = Bool.true) :
    emitted .rangeAndAssertions = some baseline ∧
    emitted .includingComparisons = some optimized ∧
    (∀ {α : Type} (observe : Files → α), observe baseline = observe optimized) ∧
    ∃ raw call control, parse baseline.impact = .ok raw ∧ parse baseline.relation = .ok call ∧
      parse baseline.control = .ok control ∧ GuardedWitnessImpact.Matches raw ∧
      GuardedWitnessRelation.checked call = Bool.true ∧ GuardedWitnessControl.checked control = Bool.true := by
  unfold check at ok
  obtain ⟨op, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨before, after, same⟩ := of_decide_eq_true ok
  refine ⟨before, after, fun observe => congrArg observe same, ?_⟩
  unfold operation at op
  split at op
  · obtain ⟨native, host⟩ := Bool.and_eq_true_iff.mp op
    obtain ⟨plan, relation⟩ := Bool.and_eq_true_iff.mp native
    exact ⟨_, _, _, by assumption, by assumption, by assumption,
      Bool.and_eq_true_iff.mp plan, relation, host⟩
  · contradiction

run_cmd do
  for root in [``selected, ``check_sound, ``GuardedWitnessRelation.sound,
      ``GuardedWitnessRelation.complete, ``GuardedWitnessRelation.decoded_iff,
      ``GuardedWitnessSource.claim_run, ``GuardedWitnessImpact.accepted_iff,
      ``GuardedWitnessOperation.preservation, ``GuardedWitnessOperation.both_branches,
      ``GuardedWitnessOperation.source_native_iff, ``GuardedWitnessControl.schedule,
      ``GuardedWitnessControl.completion_iff, ``GuardedWitnessControl.completed_native,
      ``GuardedWitnessDisclosure.callbacks_iff, ``GuardedWitnessDisclosure.staged_iff,
      ``GuardedWitnessDisclosure.published_iff, ``GuardedWitnessDisclosure.same_statement_iff,
      ``Witness.JournalLifecycle.issued_after_freeze, ``GuardedWitnessJournal.outcome,
      ``GuardedWitnessJournal.failure_suffix, ``GuardedWitnessJournal.issued_requires_completion,
      ``GuardedWitnessJournal.issuance_possible_iff,
      ``Witness.Semantics.recordInvocation_replayInvocation_matches] do
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def readFiles (dir : System.FilePath) : IO Files := do
  let load := fun (suffix : String) => do
    pure (← IO.FS.readBinFile (dir / ("GuardedWitness.claim." ++ suffix))).data
  pure ⟨← load "zkir", ← load "impact.json", ← load "witness.json", ← load "witness.control.json"⟩

private def replace (obj : Json) (key : String) (value : Json) : Except String Json := do
  discard (obj.getObjVal? key)
  pure (.obj ((← obj.getObj?).insert key value))

private def checkSchedule (raw : Json) : Except String Unit := do
  unless GuardedWitnessImpact.planHeader raw do
    throw "unexpected guarded plan fields"
  unless Verification.ImpactScheduleComparison.«matches» 4 raw GuardedWitnessImpact.referencePlan do
    throw "guarded witness schedule differs from reference"

/-- Keep both copies of the witness binding synchronized, including its
embedded relation. The two source-bound builds must reject a shared edit. -/
private def controls (files : Files) : Except String (List (String × Files)) := do
  let relation ← parse files.relation
  let impact ← parse files.impact
  let binding ← parse files.binding
  let control ← parse files.control
  let bindFiles := fun (value : Json) => do
    let text := value.compress ++ "\n"
    let updated ← replace control "binding" (.str text)
    pure {files with binding := text.toUTF8.data, control := bytes updated.pretty}
  unless (← binding.getObjValAs? String "sourceExport") == "claim" do
    throw "source export changed"
  let rebound ← bindFiles (← replace binding "sourceExport" (.str "other"))
  for body in [
      GuardedWitnessControl.functions [.yesAmount, .unit, .checkAmount, .stage]
        GuardedWitnessControl.no GuardedWitnessControl.rest,
      GuardedWitnessControl.functions GuardedWitnessControl.yes
        [.empty, .noAmount, .stage, .checkAmount] GuardedWitnessControl.rest,
      GuardedWitnessControl.functions GuardedWitnessControl.yes GuardedWitnessControl.no
        [.tail, .finish]] do
    if GuardedWitnessControl.checked (← replace control "functions" body) then
      throw "accepted changed provider order, staging or tail assertion"
  let calls ← binding.getObjValAs? (Array Json) "calls"
  let some tail := calls[3]? | throw "missing selected tail"
  let crossedTail ← replace tail "inputs" (json% ["$helper16"])
  let changedBinding ← replace binding "calls" (.arr (calls.set! 3 crossedTail))
  if GuardedWitnessControl.checked (← replace control "binding" (.str changedBinding.compress)) then
    throw "accepted crossed tail slot"
  let rows ← relation.getObjValAs? (Array Json) "instructions"
  let some assertion := rows[40]? | throw "missing assertion"
  unless (← assertion.getObjValAs? String "op") == "assert" do throw "expected final assertion"
  let dropped ← replace relation "instructions" (.arr (rows.eraseIdx! 40))
  let unguarded ← bindFiles (← replace binding "nativeRelation" dropped)
  let ops ← impact.getObjValAs? (Array Json) "operations"
  let some push := ops[3]? | throw "missing storage operand"
  unless (← push.getObjValAs? String "op") == "push" &&
      (← push.getObjValAs? _root_.Bool "storage") &&
      (← push.getObjVal? "expression") == (json% {"tag":"reference","name":"result"}) do
    throw "unexpected storage operand"
  let zero ← replace push "expression" (json% {"tag":"constant","value":"0"})
  let changed ← replace impact "operations" (.arr (ops.set! 3 zero))
  let .error "guarded witness schedule differs from reference" := checkSchedule changed |
    throw "wrong schedule refusal"
  unless !(operation {files with impact := bytes changed.compress}) do
    throw "schedule checker accepted a changed storage operand"
  let some input := ops[0]? | throw "missing public input"
  let crossed ← replace input "expression" (json% {"tag":"reference","name":"result"})
  let switched ← replace impact "operations" (.arr (ops.set! 0 crossed))
  let .error "guarded witness schedule differs from reference" := checkSchedule switched |
    throw "wrong schedule refusal"
  unless !(operation {files with impact := bytes switched.compress}) do
    throw "schedule checker accepted a crossed public input"
  Verification.NativeRelationJson.refuseLayouts
    (fun plan => operation {files with impact := bytes plan.compress}) impact
  pure [("changed source binding", rebound),
    ("dropped assertion", {unguarded with relation := bytes dropped.pretty}),
    ("changed write", {files with impact := bytes changed.compress})]

private def checkRelation (files : Files) : Except String Unit := do
  let relation ← parse files.relation
  unless GuardedWitnessRelation.checked relation do
    throw "unexpected guarded witness relation"
  let rows ← relation.getObjValAs? (Array Json) "instructions"
  for (i, key, value) in [
      (7, "encoding", json% ["0x00"]),
      (11, "inputs", json% ["%v2","%v2"]),
      (22, "input", json% "%v4"),
      (40, "cond", json% "%v19")] do
    let some row := rows[i]? | throw "missing guarded instruction"
    let changed ← replace row key value
    let mutant ← replace relation "instructions" (.arr (rows.set! i changed))
    match GuardedWitnessRelation.decode mutant with
    | .error message =>
      unless i != 40 && message == s!"unexpected Bool instruction {i}" do throw message
    | .ok program =>
      unless i == 40 && decide (program ≠ GuardedWitnessRelation.program) do
        throw s!"wrong decoded relation at row {i}"
    if GuardedWitnessRelation.checked mutant then throw s!"accepted changed row {i}"

open Witness.JournalLifecycle in
private def checkJournal (control : Json) : Except String Unit := do
  let ctx := {fixtureContext with
    entrypoint := "claim"
    capabilities := fixtureContext.capabilities.map fun grant => {grant with keyPrefix := "guarded/"}}
  unless ctx.valid && ctx.mayStage "guarded/last" && Witness.HostCasCorrelation.canonicalHash fixtureDigest do
    throw "invalid guarded journal inputs"
  let x := Verification.NativeRelation.scalar 7
  let y := Verification.NativeRelation.scalar 8
  let process := GuardedWitnessJournal.process control ctx fixtureDigest
  unless decide (process ⟨Bool.true, x, x, x⟩ =
      some (GuardedWitnessJournal.frozen ctx fixtureDigest x, .none)) do
    throw "wrong frozen journal"
  unless decide (process ⟨Bool.true, x, x, y⟩ = some (failedState ctx, .dropJournal)) do
    throw "failed tail retained the staged write"

def replay (root : System.FilePath) : IO Unit := do
  let before ← readFiles (root / "baseline")
  let after ← readFiles (root / "optimized")
  unless check before after do
    throw (IO.userError "GuardedWitness.claim differs from source emission or between modes")
  IO.ofExcept (checkRelation before)
  let control ← IO.ofExcept (parse before.control)
  IO.ofExcept (GuardedWitnessRecorder.check control)
  IO.ofExcept (checkJournal control)
  for (name, mutant) in ← IO.ofExcept (controls before) do
    if check mutant mutant || check mutant after || check before mutant then
      throw (IO.userError s!"accepted {name}")
  IO.println "GuardedWitness.claim matched 47 instructions and 5 operations. Rejected 4 relation, 2 schedule, 4 provider and 3 artifact controls."

end Noctium.GuardedWitnessComparison

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected replay directory")
  Noctium.GuardedWitnessComparison.replay root
