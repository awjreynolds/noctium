import tests.WitnessSource
import tests.ConstructorPreflight
import Noctium.Compiler

/-! Compare the production entrypoint lowerings. For these five operations
the two emitted byte strings coincide in both modes. No claim follows for
an optimization which changes either product. -/
namespace Noctium.SDKRewrites
open Lean Backend

structure Products where
  impact : Array UInt8
  relation : Array UInt8
  deriving DecidableEq

structure Selection where
  source : String
  declaration : Name
  contract : Contract
  selectedEntry : String

def entries : List Selection := [
  ⟨"WitnessSource", ``TypedWitness.ScalarWitness, TypedWitness.ScalarWitness, "claim"⟩,
  ⟨"WitnessSource", ``TypedWitness.PairWitness, TypedWitness.PairWitness, "claim"⟩,
  ⟨"WitnessSource", ``TypedWitness.PairCallArguments, TypedWitness.PairCallArguments, "claim"⟩,
  ⟨"WitnessSource", ``TypedWitness.PairCaller, TypedWitness.PairCaller, "forward"⟩,
  ⟨"ConstructorPreflight", ``ConstructorPreflight, ConstructorPreflight, "inspect"⟩]

def lower (s : Selection) (mode : Zkir.Rewrites) : Option Products := do
  let [selectedEntry] := s.contract.entrypoints | none
  guard (selectedEntry.name == s.selectedEntry && s.contract.name == s.declaration.toString)
  let ep := Passes.pruneEntrypoint selectedEntry
  let (plan, call) ← (Zkir.lowerPrunedEntrypoint s.contract.state ep mode).toOption
  let raw ← (Compiler.nativePlanJsonChecked TargetProfile.selected321 s.declaration
    s.contract.state s.contract.constructor ep plan Bool.false [] (some call)).toOption
  return ⟨(raw.compress ++ "\n").toUTF8.data, (call.pretty ++ "\n").toUTF8.data⟩

def check (s : Selection) (before after : Products) : _root_.Bool :=
  decide (lower s .rangeAndAssertions = some before ∧
    lower s .includingComparisons = some after ∧ before = after)

theorem transports {s : Selection} {before after : Products}
    (ok : check s before after = Bool.true) {α β : Type}
    (interprets : Products → α → β → Prop) (input : α) (result : β) :
    lower s .rangeAndAssertions = some before ∧
    lower s .includingComparisons = some after ∧
    (interprets before input result ↔ interprets after input result) := by
  obtain ⟨a, b, eq⟩ := of_decide_eq_true ok
  exact ⟨a, b, eq ▸ Iff.rfl⟩

run_cmd do
  for name in ← Lean.collectAxioms ``transports do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
      throwError "unapproved axiom {name} in transports"

def readProducts (root : System.FilePath) (s : Selection) (mode : String) : IO Products := do
  let path := root / s.source / mode
  let stem := s.declaration.toString ++ "." ++ s.selectedEntry
  return ⟨(← IO.FS.readBinFile (path / (stem ++ ".impact.json"))).data,
    (← IO.FS.readBinFile (path / (stem ++ ".zkir"))).data⟩

def replay (root : System.FilePath) : IO Unit := do
  let expected ← IO.FS.lines (root / "expected-entries")
  let visited := entries.map fun s => s.declaration.toString ++ "." ++ s.selectedEntry
  unless visited.toArray == expected do
    throw (IO.userError "rewrite selections differ from the ordered SDK registry")
  for s in entries do
    let before ← readProducts root s "baseline"
    let after ← readProducts root s "optimized"
    unless check s before after do
      throw (IO.userError s!"rewrite mismatch for {s.declaration}.{s.selectedEntry}")
    for bad in [{before with impact := before.impact.pop}, {before with relation := before.relation.pop}] do
      if check s bad after || check s before bad || check s bad bad then
        throw (IO.userError "accepted truncated rewrite product")
    IO.println s!"{s.declaration}.{s.selectedEntry} matched both production modes. Rejected six truncations."

end Noctium.SDKRewrites

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected paired emission directory")
  Noctium.SDKRewrites.replay root
