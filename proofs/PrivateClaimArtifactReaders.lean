import proofs.PrivateClaimArtifacts

namespace Noctium.PrivateClaimArtifactReaders

open Verification ArtifactCertificate PrivateClaimLowering PrivateClaimNativeState

def check (standalone plan call profile : ArtifactBytes.Bytes) : Except String Unit := do
  unless (← decodeProgram standalone) == program do throw "wrong standalone claim program"
  unless (← decodePlan plan) == symbolicPlan do throw "wrong symbolic claim plan"
  unless (← decodeProgram call) == callProgram do throw "wrong claim call program"
  unless decide ((← decodeProfile profile) = selectedProfile) do throw "wrong claim profile"

end Noctium.PrivateClaimArtifactReaders
