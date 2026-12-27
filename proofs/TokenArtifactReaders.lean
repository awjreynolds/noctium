import proofs.ConfidentialTokenBurnSoundness
import proofs.ConfidentialTokenBurnFromExact
import proofs.ConfidentialTokenApproveNative
import proofs.ConfidentialTokenTransferNative
import proofs.ConfidentialTokenRegisterNative
import proofs.ConfidentialTokenSweepNative
import proofs.ConfidentialTokenTransferFromNative
import proofs.ConfidentialTokenMoveNative
import proofs.ConfidentialTokenClearMemosNative
import proofs.ConfidentialTokenBurnNative
import proofs.ConfidentialTokenBurnFromNative

namespace OpenZeppelinPort.TokenArtifactReaders

open Noctium Verification

def checks : List (String × (ArtifactBytes.Bytes → ArtifactBytes.Bytes → _root_.Bool)) := [
  (ConfidentialTokenApprove.approveEntry.name, ConfidentialTokenApprove.Native.checked),
  (ConfidentialTokenTransferConservation.transferEntry.name, ConfidentialTokenTransfer.Native.checked),
  (ConfidentialTokenRegister.Native.registerEntry.name, ConfidentialTokenRegister.Native.checked),
  (ConfidentialTokenSweep.Native.sweepEntry.name, ConfidentialTokenSweep.Native.checked),
  (ConfidentialTokenTransferFrom.Native.transferFromEntry.name, ConfidentialTokenTransferFrom.Native.checked),
  (ConfidentialTokenMove.Native.moveEntry.name, ConfidentialTokenMove.Native.checked),
  (ConfidentialTokenClearMemos.Native.clearMemosEntry.name, ConfidentialTokenClearMemos.Native.checked),
  (ConfidentialTokenBurn.burnEntry.name, fun circuit plan =>
    ConfidentialTokenBurn.Native.checked circuit plan &&
    ConfidentialTokenBurn.CompleteWitness.check circuit &&
    ConfidentialTokenBurn.ImpactBytes.check plan),
  (ConfidentialTokenBurnFrom.burnFromEntry.name, fun circuit plan =>
    ConfidentialTokenBurnFrom.Native.checked circuit plan &&
    ConfidentialTokenBurnFrom.CurveCircuit.check circuit &&
    ConfidentialTokenBurnFrom.ImpactBytes.check plan)]

end OpenZeppelinPort.TokenArtifactReaders
