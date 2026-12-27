import proofs.EmittedPlan
import proofs.HelperCalls
import tests.HelperLowering
import tests.HelperLoweringPure

namespace Noctium.HelperArtifactReaders

open Verification

def check (name : String) (plan circuit : ArtifactBytes.Bytes) : Except String Unit := do
  let entry := HelperLowering.compiled name
  let vault := HelperLowering.Vault
  discard (EmittedPlan.check vault `HelperLowering.Vault entry plan)
  let left ← HelperCertificate.inspect HelperLowering.program name entry
  unless left < 16384 do throw "helper check consumed no budget"
  unless EffectCall.check vault.state entry circuit do throw s!"{name}: effect certificate refused"

def pureCircuit : Except String Unit := do
  let name := "noctium.witness-circuit.HelperLoweringPure.total.v1"
  let program := HelperLoweringPure.total.__program
  let circuit ← (Helpers.compile program name).mapError (·.message)
  let left ← HelperCertificate.inspectCircuit program name circuit
  unless left < 16384 do throw "pure helper check consumed no budget"

end Noctium.HelperArtifactReaders
