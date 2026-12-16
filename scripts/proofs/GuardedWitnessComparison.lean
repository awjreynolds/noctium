import tests.GuardedWitness
import Noctium.Compiler
import proofs.GuardedWitnessRelation

/-! The two production rewrite modes are a no-op relative to one another
for this operation. Recompute all four products from the imported source.
This checks byte identity, not correctness of the shared lowering or host. -/
namespace Noctium.GuardedWitnessComparison

open Lean Backend

structure Files where
  relation : Array UInt8
  impact : Array UInt8
  binding : Array UInt8
  control : Array UInt8
  deriving DecidableEq

def claimEntry : Entrypoint := GuardedWitness.entrypoints[0]'(by decide)

theorem selected : GuardedWitness.entrypoints = [claimEntry] ∧ claimEntry.name = "claim" ∧
    claimEntry.circuit = guardedWitnessValues := ⟨rfl, rfl, rfl⟩

private def bytes (content : String) := (content ++ "\n").toUTF8.data

/-- Reproduce the ledger-only lowering and the host binding to this ledger call,
including the distinction between compressed and pretty-printed JSON. -/
def emitted (mode : Zkir.Rewrites) : Option Files := do
  let ep := Passes.pruneEntrypoint claimEntry
  let profile := TargetProfile.selected321
  let (plan, relation) ← (Zkir.lowerPrunedEntrypoint GuardedWitness.state ep mode).toOption
  let impact ← (Compiler.nativePlanJsonChecked profile `GuardedWitness GuardedWitness.state
    GuardedWitness.constructor ep plan Bool.false [] (some relation)).toOption
  let compiled ← (Witness.compile guardedWitnessProgram "claim" "guardedWitnessValues"
    "" mode [] profile).toOption
  let bound ← (Witness.bindEntrypoint compiled relation "GuardedWitness" ep.name
    "GuardedWitness.claim.zkir" profile.name
    ((plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)).flatMap (·.bindings))
    ep.callInputs).toOption
  pure ⟨bytes relation.pretty, bytes impact.compress, bytes bound.binding.compress,
    bytes bound.plan.pretty⟩

def check (baseline optimized : Files) : _root_.Bool :=
  decide (emitted .rangeAndAssertions = some baseline ∧
    emitted .includingComparisons = some optimized ∧ baseline = optimized)

theorem check_sound {baseline optimized : Files} (ok : check baseline optimized = Bool.true) :
    emitted .rangeAndAssertions = some baseline ∧
    emitted .includingComparisons = some optimized ∧
    ∀ {α : Type} (observe : Files → α), observe baseline = observe optimized := by
  unfold check at ok
  obtain ⟨before, after, same⟩ := of_decide_eq_true ok
  exact ⟨before, after, fun observe => congrArg observe same⟩

run_cmd do
  for root in [``selected, ``check_sound, ``GuardedWitnessRelation.sound,
      ``GuardedWitnessRelation.complete, ``GuardedWitnessRelation.decoded_iff] do
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def readFiles (dir : System.FilePath) : IO Files := do
  let load := fun (suffix : String) => do
    pure (← IO.FS.readBinFile (dir / ("GuardedWitness.claim." ++ suffix))).data
  pure ⟨← load "zkir", ← load "impact.json", ← load "witness.json", ← load "witness.control.json"⟩

private def parse (raw : Array UInt8) : Except String Json := do
  let some content := String.fromUTF8? ⟨raw⟩ | throw "invalid UTF-8"
  Json.parse content

private def replace (obj : Json) (key : String) (value : Json) : Except String Json := do
  discard (obj.getObjVal? key)
  pure (.obj ((← obj.getObj?).insert key value))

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
    if GuardedWitnessRelation.checked mutant then throw s!"accepted changed row {i}"

def replay (root : System.FilePath) : IO Unit := do
  let before ← readFiles (root / "baseline")
  let after ← readFiles (root / "optimized")
  unless check before after do
    throw (IO.userError "GuardedWitness.claim differs from source emission or between modes")
  IO.ofExcept (checkRelation before)
  for (name, mutant) in ← IO.ofExcept (controls before) do
    if check mutant mutant || check mutant after || check before mutant then
      throw (IO.userError s!"accepted {name}")
  IO.println "GuardedWitness.claim matched 47 instructions. Rejected 4 relation and 3 artifact changes."

end Noctium.GuardedWitnessComparison

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected replay directory")
  Noctium.GuardedWitnessComparison.replay root
