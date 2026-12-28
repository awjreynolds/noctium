import proofs.EmittedPlan
import contracts.GuardedScalarCellAdmission
import Noctium.Verification.ShippedGuardedCertificate
import Noctium.Verification.GuardedCallArtifacts

namespace Noctium.GuardedArtifactReaders

open Backend Verification NativeRelation GuardedImpactObservation GuardedImpactTranscript
open GuardedInputTranscript GuardedScalarInput GuardedStatementConsumption

def check (plan circuit : ArtifactBytes.Bytes) : Except String Unit := do
  let contract := GuardedScalarCellAdmission
  let some selected := contract.entrypoints.find? (·.name == "update") | throw "missing guarded update"
  let expected ← EmittedPlan.check contract `GuardedScalarCellAdmission selected plan
  unless ImpactPlanStatementAgreement.matchesBytes 64 plan expected do throw "wrong guarded schedule"
  unless ShippedGuardedCertificate.check contract.state selected circuit do throw "wrong guarded certificate"
  let baseline ← (Zkir.lowerEntrypoint contract.state selected).mapError (·.message)
  let rows ← GuardedZkirArtifact.check circuit baseline
  let view ← GuardedZkirArtifact.decodeBytes circuit
  unless decide (view.rows = rows) do throw "wrong guarded rows"
  for bit in [zero, one] do
    let assignment : Assignment := fun _ => bit
    let some observations := emittedObservations assignment rows | throw "invalid guarded observations"
    let reads := activeReadValues (emittedPublicReads assignment rows)
    let inputs : Inputs := ⟨activePayloads observations, reads⟩
    unless decide (consumeArtifact circuit assignment inputs = some observations) do
      throw "guarded statement did not consume the expected transcript"
    if (consumeArtifact circuit assignment {inputs with transcriptOutputs := reads ++ [one]}).isSome then
      throw "guarded statement consumed an extra read"

end Noctium.GuardedArtifactReaders
