import proofs.EmittedPlan
import proofs.HelperCalls
import contracts.HelperLowering
import contracts.HelperLoweringPure

namespace Noctium.HelperArtifactReaders

open Verification

def check (name : String) (plan circuit : ArtifactBytes.Bytes) : Except String Unit := do
  let selected := HelperLowering.compiled name
  let vault := HelperLowering.Vault
  discard (EmittedPlan.check vault `HelperLowering.Vault selected plan)
  let left ← HelperCertificate.inspect HelperLowering.program name selected
  unless left < 16384 do throw "helper check consumed no budget"
  unless EffectCall.check vault.state selected circuit do throw s!"{name}: effect certificate refused"

def pureCircuit : Except String Unit := do
  let name := "noctium.witness-circuit.HelperLoweringPure.total.v1"
  let program := HelperLoweringPure.total.__program
  let circuit ← (Helpers.compile program name).mapError (·.message)
  let left ← HelperCertificate.inspectCircuit program name circuit
  unless left < 16384 do throw "pure helper check consumed no budget"

end Noctium.HelperArtifactReaders
