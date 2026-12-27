import proofs.ShippedOperations
import proofs.EmittedPlan

namespace Noctium.CounterArtifactReaders

open Verification ShippedOperations

def check (plan circuit : ArtifactBytes.Bytes) : Except String Unit := do
  discard (EmittedPlan.check NoctiumExamples.PrivateStateCounter `NoctiumExamples.PrivateStateCounter
    counterAdvance.source plan)
  unless ShippedCertificate.check counterAdvance.state counterAdvance.source circuit do
    throw "counter advance certificate refused"

end Noctium.CounterArtifactReaders
