import contracts.WitnessSource
import contracts.ConstructorPreflight
import Noctium.Compiler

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
  let raw ← (Compiler.nativePlanJsonChecked TargetProfile.current s.declaration
    s.contract.state s.contract.constructor ep plan Bool.false).toOption
  return ⟨(raw.compress ++ "\n").toUTF8.data, (call.pretty ++ "\n").toUTF8.data⟩

def check (s : Selection) (files : Products) : _root_.Bool :=
  decide (lower s .rangeAndAssertions = some files)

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
    unless check s before do
      throw (IO.userError s!"rewrite mismatch for {s.declaration}.{s.selectedEntry}")
    for bad in [{before with impact := before.impact.pop}, {before with relation := before.relation.pop}] do
      if check s bad then
        throw (IO.userError "accepted truncated rewrite product")
    IO.println s!"{s.declaration}.{s.selectedEntry} matched the default emission. Rejected two truncations."

end Noctium.SDKRewrites

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected paired emission directory")
  Noctium.SDKRewrites.replay root
