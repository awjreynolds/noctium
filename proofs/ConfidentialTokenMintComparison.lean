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

def render (mode : Zkir.Rewrites) (plan : Impact.Plan) (relation : Json) : Option Files := do
  let profile := TargetProfile.current
  let impact ← (Compiler.nativePlanJsonChecked profile `OpenZeppelinPort.ConfidentialToken
    ConfidentialToken.state ConfidentialToken.constructor pruned plan Bool.false).toOption
  let compiled ← (Witness.compile creditPending.__program
    "noctium.witness-circuit.OpenZeppelinPort.creditPending.v1" "OpenZeppelinPort.creditPending"
    "" mode).toOption
  let bound ← (Witness.bindEntrypoint compiled relation "OpenZeppelinPort.ConfidentialToken"
    pruned.name "OpenZeppelinPort.ConfidentialToken.mint.zkir" profile.name
    ((plan.reads.drop (Impact.publicInputReadCount pruned.circuit.inputs)).flatMap (·.bindings))
    pruned.callInputs).toOption
  pure ⟨bytes relation.pretty, bytes impact.compress, bytes bound.binding.compress,
    bytes bound.plan.pretty⟩

def check (baseline : Files) : _root_.Bool :=
  match Zkir.lowerPrunedEntrypoint ConfidentialToken.state pruned .rangeAndAssertions with
  | .error _ => Bool.false
  | .ok (plan, program) => decide (render .rangeAndAssertions plan program = some baseline)

theorem check_sound {baseline : Files} (ok : check baseline = Bool.true) :
    ∃ plan program,
      Zkir.lowerPrunedEntrypoint ConfidentialToken.state (Passes.pruneEntrypoint mintEntry)
        .rangeAndAssertions = .ok (plan, program) ∧
      render .rangeAndAssertions plan program = some baseline := by
  unfold check at ok
  split at ok
  · contradiction
  next plan program lowered => exact ⟨plan, program, lowered, of_decide_eq_true ok⟩

def readFiles (base : String) : IO Files := do
  let load := fun (suffix : String) => do
    pure (← IO.FS.readBinFile (base ++ "." ++ suffix)).data
  pure ⟨← load "zkir", ← load "impact.json", ← load "witness.json", ← load "witness.control.json"⟩

end OpenZeppelinPort.ConfidentialTokenMintComparison
