import proofs.SDKComparisonCost
import tests.WitnessSource
import tests.ConstructorPreflight
import examples.BoundedScalars

/-! Run against the paired emission directory from replay-sdk-rewrites.sh.
Counts below concern ZKIR instructions. The artificial prices in the controls
exercise both sides of the price assumption, without estimating native cost. -/
namespace Noctium.SDKComparisonCost.Replay
open Lean Backend Backend.RangeDedup

run_cmd do
  let env ← getEnv
  for root in [``retained, ``exact_counts, ``cost_bound, ``accepted] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing comparison accounting theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private structure Sample where
  source : String
  contract : Contract
  selected : String
  instructions : Nat
  comparisons : Nat
  replacements : Nat

private def sdk : List Sample := [
  ⟨"WitnessSource", TypedWitness.ScalarWitness, "claim", 30, 0, 0⟩,
  ⟨"WitnessSource", TypedWitness.PairWitness, "claim", 36, 0, 0⟩,
  ⟨"WitnessSource", TypedWitness.PairCallArguments, "claim", 34, 0, 0⟩,
  ⟨"WitnessSource", TypedWitness.PairCaller, "forward", 84, 0, 0⟩,
  ⟨"ConstructorPreflight", ConstructorPreflight, "inspect", 23, 0, 0⟩]

private def bounded : Sample := ⟨"bs", BoundedScalars, "apply", 35, 5, 2⟩

private def Sample.operation (s : Sample) := s.contract.name ++ "." ++ s.selected

private def loadRows (root : System.FilePath) (s : Sample) (mode : String)
    (rewrite : Zkir.Rewrites) : IO (Array Json) := do
  let dir := if s.source == "bs" then root / ("bs-" ++ mode) else root / s.source / mode
  let [ep] := s.contract.entrypoints
    | throw (IO.userError s!"expected a single entrypoint in {s.operation}")
  unless ep.name == s.selected do throw (IO.userError s!"wrong entrypoint for {s.operation}")
  let .ok program := Zkir.lowerEntrypoint s.contract.state ep rewrite
    | throw (IO.userError s!"{mode} lowering failed for {s.operation}")
  let raw ← IO.FS.readBinFile (dir / (s.operation ++ ".zkir"))
  unless raw == (program.pretty ++ "\n").toUTF8 do
    throw (IO.userError s!"{mode} bytes differ from fresh lowering of {s.operation}")
  let .ok rows := Native.arrayField program "instructions"
    | throw (IO.userError s!"missing instructions in {s.operation}")
  return rows

private def check (before after : Array Json) : _root_.Bool :=
  after == reuseComparisons before && after.size == before.size &&
    keys after == (keys before).eraseDups &&
    (keys after).length + duplicates before == (keys before).length &&
    copies after == copies before + duplicates before

private def controls : IO Unit := do
  let cmp (a b : String) (width : Nat) (dest : String) := Json.mkObj [
    ("op", toJson "less_than"), ("a", toJson a), ("b", toJson b),
    ("bits", toJson width), ("output", toJson dest)]
  let first := cmp "%a" "%b" 8 "%0"
  let reverse := cmp "%b" "%a" 8 "%1"
  let wide := cmp "%a" "%b" 9 "%2"
  let extra := (cmp "%a" "%b" 8 "%3").setObjVal! "extra" (.bool Bool.true)
  let old := comparisonCopyJson "%1" "%4"
  let before := #[first, reverse, wide, extra, old, cmp "%a" "%b" 8 "%5", cmp "%a" "%b" 8 "%6"]
  let after := #[first, reverse, wide, extra, old, comparisonCopyJson "%0" "%5",
    comparisonCopyJson "%0" "%6"]
  unless check #[] #[] && check before after && keys after ==
      [("%a", "%b", 8), ("%b", "%a", 8), ("%a", "%b", 9)] &&
      duplicates before == 2 && copies before == 1 && copies after == 3 do
    throw (IO.userError "wrong key, repetition, malformed row or existing copy accounting")
  -- The last mutation keeps every count and key unchanged, including copy count.
  for changed in [before, after.pop, after.set! 1 (comparisonCopyJson "%0" "%1"),
      after.set! 2 (comparisonCopyJson "%0" "%2"), after.set! 3 (comparisonCopyJson "%0" "%3"),
      after.set! 6 (comparisonCopyJson "%5" "%6")] do
    if check before changed then throw (IO.userError "accepted a changed comparison rewrite")
  let price (comparison copy : Nat) (row : Json) :=
    if (comparison? row).isSome then comparison else copies #[row] * copy
  unless cost (price 3 1) after + 2 * duplicates before == cost (price 3 1) before &&
      cost (price 1 1) after == cost (price 1 1) before &&
      cost (price 1 3) after > cost (price 1 3) before do
    throw (IO.userError "comparison price assumption control failed")

def replay (root : System.FilePath) : IO Unit := do
  unless (← IO.FS.lines (root / "expected-entries")) == (sdk.map Sample.operation).toArray do
    throw (IO.userError "comparison samples differ from the ordered SDK registry")
  controls
  for s in sdk ++ [bounded] do
    let before ← loadRows root s "baseline" .rangeAndAssertions
    let after ← loadRows root s "optimized" .includingComparisons
    unless check before after && before.size == s.instructions &&
        (keys before).length == s.comparisons && copies before == 0 &&
        duplicates before == s.replacements do
      throw (IO.userError s!"comparison accounting failed for {s.operation}")
    IO.println s!"{s.operation} retained {after.size} instructions, {(keys after).length} comparisons and {copies after} copies."

end Noctium.SDKComparisonCost.Replay

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected paired emission directory")
  Noctium.SDKComparisonCost.Replay.replay root
