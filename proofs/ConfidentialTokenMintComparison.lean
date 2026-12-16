import proofs.ConfidentialTokenMintSupply
import Noctium.Compiler

namespace OpenZeppelinPort.ConfidentialTokenMintComparison

open Noctium Noctium.Backend Lean
open ConfidentialTokenMintSupply (mintEntry)

structure Files where
  relation : Array UInt8
  impact : Array UInt8
  binding : Array UInt8
  control : Array UInt8
  deriving DecidableEq

private def bytes (text : String) := (text ++ "\n").toUTF8.data

private def pruned := Passes.pruneEntrypoint mintEntry

/-- Rebuild the ledger-only files from the source witness program and the
accepted lowering. Both modes must also agree on the host control program. -/
def render (mode : Zkir.Rewrites) (plan : Impact.Plan) (relation : Json) : Option Files := do
  let profile := TargetProfile.selected321
  let impact ← (Compiler.nativePlanJsonChecked profile `OpenZeppelinPort.ConfidentialToken
    ConfidentialToken.state ConfidentialToken.constructor pruned plan Bool.false [] (some relation)).toOption
  let compiled ← (Witness.compile creditPending.__program
    "noctium.witness-circuit.OpenZeppelinPort.creditPending.v1" "OpenZeppelinPort.creditPending"
    "" mode [] profile).toOption
  let bound ← (Witness.bindEntrypoint compiled relation "OpenZeppelinPort.ConfidentialToken"
    pruned.name "OpenZeppelinPort.ConfidentialToken.mint.zkir" profile.name
    ((plan.reads.drop (Impact.publicInputReadCount pruned.circuit.inputs)).flatMap (·.bindings))
    pruned.callInputs).toOption
  pure ⟨bytes relation.pretty, bytes impact.compress, bytes bound.binding.compress,
    bytes bound.plan.pretty⟩

def check (baseline optimized : Files) : _root_.Bool :=
  match Zkir.lowerPrunedEntrypoint ConfidentialToken.state pruned .rangeAndAssertions with
  | .error _ => Bool.false
  | .ok (plan, program) =>
    match Native.arrayField program "instructions" with
    | .error _ => Bool.false
    | .ok rows => decide ((RangeDedup.comparisonKeys rows.toList).Nodup ∧
        render .rangeAndAssertions plan program = some baseline ∧
        render .includingComparisons plan program = some optimized ∧ baseline = optimized)

/-- Derive acceptance of the second complete lowering from distinct comparison
keys in the first. Equality of all four files carries the byte-indexed
preservation result across the two fresh builds. -/
theorem check_sound {baseline optimized : Files} (ok : check baseline optimized = Bool.true) :
    ∃ plan program,
      Zkir.lowerPrunedEntrypoint ConfidentialToken.state (Passes.pruneEntrypoint mintEntry)
        .rangeAndAssertions = .ok (plan, program) ∧
      Zkir.lowerPrunedEntrypoint ConfidentialToken.state (Passes.pruneEntrypoint mintEntry)
        .includingComparisons = .ok (plan, program) ∧
      render .rangeAndAssertions plan program = some baseline ∧
      render .includingComparisons plan program = some optimized ∧
      baseline = optimized := by
  unfold check at ok
  split at ok
  · contradiction
  next plan program lowered =>
    split at ok
    · contradiction
    next rows emitted =>
      obtain ⟨distinct, rendered⟩ := of_decide_eq_true ok
      exact ⟨plan, program, lowered,
        Zkir.lowerPrunedEntrypoint_comparison_fixed _ mintEntry plan program rows lowered
          emitted (RangeDedup.reuseComparisons_of_distinct rows distinct), rendered⟩

def readFiles (base : String) : IO Files := do
  let load := fun (suffix : String) => do
    pure (← IO.FS.readBinFile (base ++ "." ++ suffix)).data
  pure ⟨← load "zkir", ← load "impact.json", ← load "witness.json", ← load "witness.control.json"⟩

end OpenZeppelinPort.ConfidentialTokenMintComparison
