#!/usr/bin/env bash
# Check the source theorems against freshly emitted token call and burn histories.
set -euo pipefail
umask 077
case "$#:${1:-}" in
  0:) compare=0 ;;
  1:--compare) compare=1 ;;
  *) echo "usage: $0 [--compare]" >&2; exit 2 ;;
esac
if [[ ! -f "${NOCTIUM_BURN_FROM_PROOF_SRS:-}" ]]; then
  echo "missing input: set NOCTIUM_BURN_FROM_PROOF_SRS to the K16 parameter file bls_midnight_2p16" >&2
  exit 2
fi
if [[ "$NOCTIUM_BURN_FROM_PROOF_SRS" != /* ]]; then
  export NOCTIUM_BURN_FROM_PROOF_SRS="$PWD/$NOCTIUM_BURN_FROM_PROOF_SRS"
fi
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH NOCTIUM_TRANSFER_RESULT NOCTIUM_BURN_FROM_FIXTURE
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/token-transfer.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
source scripts/proofs/mint-source-closure.sh proofs.ConfidentialTokenTransferOperation \
  proofs.ConfidentialTokenBurnOperation proofs.ConfidentialTokenBurnFromLedger \
  proofs.ConfidentialTokenEscrowExample proofs.ConfidentialTokenMintImpactMachine \
  proofs.ConfidentialTokenMintImpactGroups proofs.StoredOperands \
  proofs.ConfidentialTokenTotalSupply proofs.ConfidentialTokenApproveHistory

emit_token() {
  local output=$1
  shift
  isolated_lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
    --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
    --emit ledger --emit witness --output "$output" "$@"
}
emit_token "$scratch/artifacts"
if [[ $compare == 1 ]]; then
  emit_token "$scratch/comparison" --dedup-range-checks
  diff -qr "$scratch/artifacts" "$scratch/comparison"
  echo "Token comparison reuse matches the complete default emission byte for byte"
fi
# The native getter checks the emitted ZKIR and Impact files during elaboration.
lake build Noctium.Verification Noctium.Verification.GenericStateVM Noctium.Verification.ScalarNormalization \
  Noctium.Verification.NativeRelationJson Noctium.Verification.NativeState \
  Noctium.Verification.ImpactScheduleComparison
export NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR="$scratch/artifacts"
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenTotalSupplyNative.olean" \
  proofs/ConfidentialTokenTotalSupplyNative.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenEscrowSupplyNative.olean" \
  proofs/ConfidentialTokenEscrowSupplyNative.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromNativeSupply.olean" \
  proofs/ConfidentialTokenBurnFromNativeSupply.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnSettlement.olean" \
  proofs/ConfidentialTokenBurnSettlement.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromImpactSupply.olean" \
  proofs/ConfidentialTokenBurnFromImpactSupply.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromNativeEscrow.olean" \
  proofs/ConfidentialTokenBurnFromNativeEscrow.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEscrowGroups.olean" \
  proofs/ConfidentialTokenBurnFromEscrowGroups.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEscrowResults.olean" \
  proofs/ConfidentialTokenBurnFromEscrowResults.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromSpendEpoch.olean" \
  proofs/ConfidentialTokenBurnFromSpendEpoch.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromPairFrame.olean" \
  proofs/ConfidentialTokenBurnFromPairFrame.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEpochInit.olean" \
  proofs/ConfidentialTokenBurnFromEpochInit.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEpochGroups.olean" \
  proofs/ConfidentialTokenBurnFromEpochGroups.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEpochOwner.olean" \
  proofs/ConfidentialTokenBurnFromEpochOwner.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromOwnerGroups.olean" \
  proofs/ConfidentialTokenBurnFromOwnerGroups.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEscrowRead.olean" \
  proofs/ConfidentialTokenBurnFromEscrowRead.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromReadGroups.olean" \
  proofs/ConfidentialTokenBurnFromReadGroups.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromStreams.olean" \
  proofs/ConfidentialTokenBurnFromStreams.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromRegistration.olean" \
  proofs/ConfidentialTokenBurnFromRegistration.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromRegistrationGroups.olean" \
  proofs/ConfidentialTokenBurnFromRegistrationGroups.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromArguments.olean" \
  proofs/ConfidentialTokenBurnFromArguments.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnReads.olean" \
  proofs/ConfidentialTokenBurnReads.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnReadCircuit.olean" \
  proofs/ConfidentialTokenBurnReadCircuit.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromImpactRun.olean" \
  proofs/ConfidentialTokenBurnFromImpactRun.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromRelation.olean" \
  proofs/ConfidentialTokenBurnFromRelation.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromFullCircuit.olean" \
  proofs/ConfidentialTokenBurnFromFullCircuit.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromNativeOpening.olean" \
  proofs/ConfidentialTokenBurnFromNativeOpening.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromNativeRecord.olean" \
  proofs/ConfidentialTokenBurnFromNativeRecord.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromNativeOwner.olean" \
  proofs/ConfidentialTokenBurnFromNativeOwner.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromNativeMemo.olean" \
  proofs/ConfidentialTokenBurnFromNativeMemo.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromNativeBytes.olean" \
  proofs/ConfidentialTokenBurnFromNativeBytes.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromNativeDerivation.olean" \
  proofs/ConfidentialTokenBurnFromNativeDerivation.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnCircuit.olean" \
  proofs/ConfidentialTokenBurnCircuit.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnOpenings.olean" \
  proofs/ConfidentialTokenBurnOpenings.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnDerivation.olean" \
  proofs/ConfidentialTokenBurnDerivation.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnBalance.olean" \
  proofs/ConfidentialTokenBurnBalance.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnCaller.olean" \
  proofs/ConfidentialTokenBurnCaller.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnGuards.olean" \
  proofs/ConfidentialTokenBurnGuards.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnProgram.olean" \
  proofs/ConfidentialTokenBurnProgram.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnChecked.olean" \
  proofs/ConfidentialTokenBurnChecked.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromNativeProgram.olean" \
  proofs/ConfidentialTokenBurnFromNativeProgram.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromPrivateInputs.olean" \
  proofs/ConfidentialTokenBurnFromPrivateInputs.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromPrivateTape.olean" \
  proofs/ConfidentialTokenBurnFromPrivateTape.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnPrivateTape.olean" \
  proofs/ConfidentialTokenBurnPrivateTape.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnDebitWitness.olean" \
  proofs/ConfidentialTokenBurnDebitWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromDebitWitness.olean" \
  proofs/ConfidentialTokenBurnFromDebitWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromCallerWitness.olean" \
  proofs/ConfidentialTokenBurnFromCallerWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromCallerBinding.olean" \
  proofs/ConfidentialTokenBurnFromCallerBinding.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnGuardWitness.olean" \
  proofs/ConfidentialTokenBurnGuardWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnReadWitness.olean" \
  proofs/ConfidentialTokenBurnReadWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnCurveWitness.olean" \
  proofs/ConfidentialTokenBurnCurveWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnPrepareCurve.olean" \
  proofs/ConfidentialTokenBurnPrepareCurve.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnCoverage.olean" \
  proofs/ConfidentialTokenBurnCoverage.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnRecordWitness.olean" \
  proofs/ConfidentialTokenBurnRecordWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnCallerWitness.olean" \
  proofs/ConfidentialTokenBurnCallerWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnDigestWitness.olean" \
  proofs/ConfidentialTokenBurnDigestWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnCompleteWitness.olean" \
  proofs/ConfidentialTokenBurnCompleteWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnPrepare.olean" \
  proofs/ConfidentialTokenBurnPrepare.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEpochWitness.olean" \
  proofs/ConfidentialTokenBurnFromEpochWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromCounterSetup.olean" \
  proofs/ConfidentialTokenBurnFromCounterSetup.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromLedgerCounter.olean" \
  proofs/ConfidentialTokenBurnFromLedgerCounter.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromRecordInputs.olean" \
  proofs/ConfidentialTokenBurnFromRecordInputs.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromRecordCircuit.olean" \
  proofs/ConfidentialTokenBurnFromRecordCircuit.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromLedgerRecord.olean" \
  proofs/ConfidentialTokenBurnFromLedgerRecord.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromRandomizers.olean" \
  proofs/ConfidentialTokenBurnFromRandomizers.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromCurveWitness.olean" \
  proofs/ConfidentialTokenBurnFromCurveWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromCurveCircuit.olean" \
  proofs/ConfidentialTokenBurnFromCurveCircuit.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromCompleteWitness.olean" \
  proofs/ConfidentialTokenBurnFromCompleteWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromSourceArguments.olean" \
  proofs/ConfidentialTokenBurnFromSourceArguments.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromSourceEncoding.olean" \
  proofs/ConfidentialTokenBurnFromSourceEncoding.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromSourceRun.olean" \
  proofs/ConfidentialTokenBurnFromSourceRun.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEpochTrace.olean" \
  proofs/ConfidentialTokenBurnFromEpochTrace.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEpochInitialization.olean" \
  proofs/ConfidentialTokenBurnFromEpochInitialization.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEpochSuccess.olean" \
  proofs/ConfidentialTokenBurnFromEpochSuccess.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEpochHistory.olean" \
  proofs/ConfidentialTokenBurnFromEpochHistory.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromImpactOperands.olean" \
  proofs/ConfidentialTokenBurnFromImpactOperands.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromSourceImpact.olean" \
  proofs/ConfidentialTokenBurnFromSourceImpact.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromStoredWrite.olean" \
  proofs/ConfidentialTokenBurnFromStoredWrite.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromSuccessor.olean" \
  proofs/ConfidentialTokenBurnFromSuccessor.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromImpactBytes.olean" \
  proofs/ConfidentialTokenBurnFromImpactBytes.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnImpactBytes.olean" \
  proofs/ConfidentialTokenBurnImpactBytes.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnHistory.olean" \
  proofs/ConfidentialTokenBurnHistory.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromImpactGuards.olean" \
  proofs/ConfidentialTokenBurnFromImpactGuards.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromImpactArtifact.olean" \
  proofs/ConfidentialTokenBurnFromImpactArtifact.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEscrowFrame.olean" \
  proofs/ConfidentialTokenBurnFromEscrowFrame.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromSourceReturns.olean" \
  proofs/ConfidentialTokenBurnFromSourceReturns.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromSourceScalars.olean" \
  proofs/ConfidentialTokenBurnFromSourceScalars.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromSourceSeed.olean" \
  proofs/ConfidentialTokenBurnFromSourceSeed.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromSourceKeys.olean" \
  proofs/ConfidentialTokenBurnFromSourceKeys.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromSourceCurve.olean" \
  proofs/ConfidentialTokenBurnFromSourceCurve.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromSourceArtifact.olean" \
  proofs/ConfidentialTokenBurnFromSourceArtifact.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromMapUpdate.olean" \
  proofs/ConfidentialTokenBurnFromMapUpdate.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnSourceState.olean" \
  proofs/ConfidentialTokenBurnSourceState.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnSuccessor.olean" \
  proofs/ConfidentialTokenBurnSuccessor.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnLedgerWitness.olean" \
  proofs/ConfidentialTokenBurnLedgerWitness.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEncodedEscrow.olean" \
  proofs/ConfidentialTokenBurnFromEncodedEscrow.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromSourceFrame.olean" \
  proofs/ConfidentialTokenBurnFromSourceFrame.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromEncodedCounter.olean" \
  proofs/ConfidentialTokenBurnFromEncodedCounter.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromFullSuccessor.olean" \
  proofs/ConfidentialTokenBurnFromFullSuccessor.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromArtifactHistory.olean" \
  proofs/ConfidentialTokenBurnFromArtifactHistory.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFromArtifactRetry.olean" \
  proofs/ConfidentialTokenBurnFromArtifactRetry.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnSourceHashes.olean" \
  proofs/ConfidentialTokenBurnSourceHashes.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnSourcePoints.olean" \
  proofs/ConfidentialTokenBurnSourcePoints.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnSourceGuards.olean" \
  proofs/ConfidentialTokenBurnSourceGuards.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnSourceCalls.olean" \
  proofs/ConfidentialTokenBurnSourceCalls.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnSourceTrace.olean" \
  proofs/ConfidentialTokenBurnSourceTrace.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnSourceInputs.olean" \
  proofs/ConfidentialTokenBurnSourceInputs.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnSourceExecution.olean" \
  proofs/ConfidentialTokenBurnSourceExecution.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnSourceComplete.olean" \
  proofs/ConfidentialTokenBurnSourceComplete.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnSourceHistory.olean" proofs/ConfidentialTokenBurnSourceHistory.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnPreflight.olean" proofs/ConfidentialTokenBurnPreflight.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnRecover.olean" proofs/ConfidentialTokenBurnRecover.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnAdmission.olean" proofs/ConfidentialTokenBurnAdmission.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnRecoverGuards.olean" proofs/ConfidentialTokenBurnRecoverGuards.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnRecoverCurve.olean" proofs/ConfidentialTokenBurnRecoverCurve.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnRecoverValidation.olean" proofs/ConfidentialTokenBurnRecoverValidation.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnReconstruct.olean" proofs/ConfidentialTokenBurnReconstruct.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnForwardPrefix.olean" proofs/ConfidentialTokenBurnForwardPrefix.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnForwardSuffix.olean" proofs/ConfidentialTokenBurnForwardSuffix.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnForwardChecks.olean" proofs/ConfidentialTokenBurnForwardChecks.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnForwardInputs.olean" proofs/ConfidentialTokenBurnForwardInputs.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnForwardOutputs.olean" proofs/ConfidentialTokenBurnForwardOutputs.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnForwardRecords.olean" proofs/ConfidentialTokenBurnForwardRecords.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnForwardWrites.olean" proofs/ConfidentialTokenBurnForwardWrites.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnForwardEffects.olean" proofs/ConfidentialTokenBurnForwardEffects.lean
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnSoundness.olean" proofs/ConfidentialTokenBurnSoundness.lean
for part in SourceCalls SourcePrepare Forward Recover RecoverRecord RecoverCurve RecoverWitness \
  RecoverPlan RecoverLedger TotalInputs TotalSteps TotalChecks TotalOutputs TotalRecords \
  TotalReads TotalCounter TotalEffects Soundness Exact; do
  isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnFrom$part.olean" \
    "proofs/ConfidentialTokenBurnFrom$part.lean"
done
for part in NativeSteps NativeExpression NativeInputs NativePlan NativeLedger NativeMachine \
  NativeEffects NativeCheck NativeAccess NativeWrites NativeWalk NativeInterpreter NativeCircuit \
  NativeCall NativeGroups NativeWitness NativeExact ApproveNative TransferNative \
  RegisterNative SweepNative TransferFromNative MoveNative ClearMemosNative BurnNative \
  BurnFromNative ReadsNative; do
  isolated_lean -o "$scratch/oleans/proofs/ConfidentialToken$part.olean" \
    "proofs/ConfidentialToken$part.lean"
done
isolated_lean -o "$scratch/oleans/proofs/ConfidentialTokenBurnHistorySoundness.olean" proofs/ConfidentialTokenBurnHistorySoundness.lean

cat > "$scratch/Axioms.lean" <<'EOF'
import Lean
import proofs.ConfidentialTokenTransferOperation
import proofs.ConfidentialTokenBurnOperation
import proofs.ConfidentialTokenBurnSettlement
import proofs.ConfidentialTokenBurnSuccessor
import proofs.ConfidentialTokenBurnLedgerWitness
import proofs.ConfidentialTokenBurnHistorySoundness
import proofs.ConfidentialTokenBurnHistory
import proofs.ConfidentialTokenBurnCompleteWitness
import proofs.ConfidentialTokenBurnPrepare
import proofs.ConfidentialTokenBurnFromLedger
import proofs.ConfidentialTokenApproveReplacement
import proofs.ConfidentialTokenApproveHistory
import proofs.ConfidentialTokenApproveMemoOpen
import proofs.ConfidentialTokenEscrowHistory
import proofs.ConfidentialTokenEscrowConservation
import proofs.ConfidentialTokenEscrowExample
import proofs.ConfidentialTokenTotalSupplyNative
import proofs.ConfidentialTokenEscrowSupplyNative
import proofs.ConfidentialTokenBurnFromNativeSupply
import proofs.ConfidentialTokenBurnFromImpactSupply
import proofs.ConfidentialTokenBurnFromNativeEscrow
import proofs.ConfidentialTokenBurnFromEscrowGroups
import proofs.ConfidentialTokenBurnFromEscrowResults
import proofs.ConfidentialTokenBurnFromSpendEpoch
import proofs.ConfidentialTokenBurnFromEpochInit
import proofs.ConfidentialTokenBurnFromEpochGroups
import proofs.ConfidentialTokenBurnFromEpochOwner
import proofs.ConfidentialTokenBurnFromOwnerGroups
import proofs.ConfidentialTokenBurnFromEscrowRead
import proofs.ConfidentialTokenBurnFromReadGroups
import proofs.ConfidentialTokenBurnFromStreams
import proofs.ConfidentialTokenBurnFromRegistration
import proofs.ConfidentialTokenBurnFromRegistrationGroups
import proofs.ConfidentialTokenBurnFromArguments
import proofs.ConfidentialTokenBurnFromImpactRun
import proofs.ConfidentialTokenBurnFromFullCircuit
import proofs.ConfidentialTokenBurnFromNativeOpening
import proofs.ConfidentialTokenBurnFromNativeRecord
import proofs.ConfidentialTokenBurnFromNativeOwner
import proofs.ConfidentialTokenBurnFromNativeBytes
import proofs.ConfidentialTokenBurnFromNativeDerivation
import proofs.ConfidentialTokenBurnFromNativeProgram
import proofs.ConfidentialTokenBurnFromPrivateTape
import proofs.ConfidentialTokenBurnFromDebitWitness
import proofs.ConfidentialTokenBurnFromCallerWitness
import proofs.ConfidentialTokenBurnFromEpochWitness
import proofs.ConfidentialTokenBurnFromCounterSetup
import proofs.ConfidentialTokenBurnFromLedgerCounter
import proofs.ConfidentialTokenBurnFromRecordCircuit
import proofs.ConfidentialTokenBurnFromLedgerRecord
import proofs.ConfidentialTokenBurnFromRandomizers
import proofs.ConfidentialTokenBurnFromCurveCircuit
import proofs.ConfidentialTokenBurnFromCompleteWitness
import proofs.ConfidentialTokenBurnFromSourceArguments
import proofs.ConfidentialTokenBurnFromSourceEncoding
import proofs.ConfidentialTokenBurnFromSourceRun
import proofs.ConfidentialTokenBurnFromEpochSuccess
import proofs.ConfidentialTokenBurnFromEpochHistory
import proofs.ConfidentialTokenBurnFromSourceImpact
import proofs.ConfidentialTokenBurnFromSuccessor
import proofs.ConfidentialTokenBurnFromImpactArtifact
import proofs.ConfidentialTokenBurnFromEscrowFrame
import proofs.ConfidentialTokenBurnFromSourceArtifact
import proofs.ConfidentialTokenBurnFromEncodedEscrow
import proofs.ConfidentialTokenBurnFromFullSuccessor
import proofs.ConfidentialTokenBurnFromExact
import proofs.ConfidentialTokenBurnFromArtifactRetry
import proofs.ConfidentialTokenApproveNative
import proofs.ConfidentialTokenTransferNative
import proofs.ConfidentialTokenRegisterNative
import proofs.ConfidentialTokenSweepNative
import proofs.ConfidentialTokenTransferFromNative
import proofs.ConfidentialTokenMoveNative
import proofs.ConfidentialTokenClearMemosNative
import proofs.ConfidentialTokenBurnNative
import proofs.ConfidentialTokenBurnFromNative
import proofs.ConfidentialTokenReadsNative

open Lean OpenZeppelinPort
open ConfidentialTokenTransferConservation ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenTransferLedger ConfidentialTokenTransferOperation

run_cmd do
  let roots := [
    ``ConfidentialTokenTotalSupply.functional, ``ConfidentialTokenTotalSupply.privacy,
    ``ConfidentialTokenTotalSupply.totalSupply_run,
    ``ConfidentialTokenTotalSupply.malformed_missing_supply_rejected,
    ``ConfidentialTokenTotalSupply.changed_output_rejected,
    ``ConfidentialTokenTotalSupplyNative.native_sound_arbitrary,
    ``ConfidentialTokenTotalSupplyNative.native_read_iff,
    ``ConfidentialTokenApprove.EscrowHistory.supply_debit,
    ``ConfidentialTokenApprove.EscrowHistory.native_getter_iff,
    ``ConfidentialTokenApprove.EscrowHistory.stale_getter_rejected,
    ``ConfidentialTokenBurn.Settlement.source_settlement,
    ``ConfidentialTokenBurn.Settlement.exact_debit,
    ``ConfidentialTokenBurn.Reads.run_plan_iff,
    ``ConfidentialTokenBurn.Reads.source_run,
    ``ConfidentialTokenBurn.ReadCircuit.transcript,
    ``ConfidentialTokenBurn.ReadCircuit.execute_iff,
    ``ConfidentialTokenBurn.ReadCircuit.public_inputs,
    ``ConfidentialTokenBurn.Circuit.ordered,
    ``ConfidentialTokenBurn.Circuit.transcript,
    ``ConfidentialTokenBurn.NativeOpening.debit_openings,
    ``ConfidentialTokenBurn.Derivation.scalars,
    ``ConfidentialTokenBurn.Balance.stored_debit,
    ``ConfidentialTokenBurn.Balance.ciphertext_delta,
    ``ConfidentialTokenBurn.Guards.key_nonidentity_randomizer_nonzero,
    ``ConfidentialTokenBurn.NativeProgram.check_sound,
    ``ConfidentialTokenBurn.NativeCaller.binds_identity,
    ``ConfidentialTokenBurn.NativeProgram.checked_burn,
    ``ConfidentialTokenBurn.NativeProgram.checked_execution,
    ``ConfidentialTokenBurn.ImpactBytes.run_iff,
    ``ConfidentialTokenBurn.burn_tree_update,
    ``ConfidentialTokenBurn.SourceState.source_executes,
    ``ConfidentialTokenBurn.SourceState.successor_iff,
    ``ConfidentialTokenBurn.SourceState.source_successor,
    ``ConfidentialTokenBurn.History.stale_plan,
    ``ConfidentialTokenBurn.History.plan_total,
    ``ConfidentialTokenBurn.PrivateTape.construct,
    ``ConfidentialTokenBurn.DebitWitness.construct_iff,
    ``ConfidentialTokenBurn.DebitWitness.differences,
    ``ConfidentialTokenBurn.RecordWitness.installed,
    ``ConfidentialTokenBurn.RecordWitness.constraints,
    ``ConfidentialTokenBurn.PrepareCurve.prepare_iff,
    ``ConfidentialTokenBurn.CallerWitness.construct_iff,
    ``ConfidentialTokenBurn.DigestWitness.constraints,
    ``ConfidentialTokenBurn.CompleteWitness.construct_iff,
    ``ConfidentialTokenBurn.Prepare.satisfies_iff,
    ``ConfidentialTokenBurn.LedgerWitness.read_iff,
    ``ConfidentialTokenBurn.LedgerWitness.prepared,
    ``ConfidentialTokenBurn.LedgerWitness.execute,
    ``ConfidentialTokenBurn.LedgerWitness.source_match,
    ``ConfidentialTokenBurn.SourceTrace.extract,
    ``ConfidentialTokenBurn.SourceInputs.decoded,
    ``ConfidentialTokenBurn.SourceExecution.prepared,
    ``ConfidentialTokenBurn.SourceComplete.source_to_witness,
    ``ConfidentialTokenBurn.SourceHistory.replay,
    ``ConfidentialTokenBurn.SourceHistory.accounting,
    ``ConfidentialTokenBurn.SourceHistory.spent,
    ``ConfidentialTokenBurn.SourceHistory.plan_supply,
    ``ConfidentialTokenBurn.Preflight.necessary,
    ``ConfidentialTokenBurn.Preflight.equivalent,
    ``ConfidentialTokenBurn.Preflight.accepted,
    ``ConfidentialTokenBurn.Preflight.mixed,
    ``ConfidentialTokenBurn.Recover.private_inputs,
    ``ConfidentialTokenBurn.Admission.record,
    ``ConfidentialTokenBurn.Admission.decode,
    ``ConfidentialTokenBurn.Admission.funded,
    ``ConfidentialTokenBurn.Admission.admitted,
    ``ConfidentialTokenBurn.Admission.recover,
    ``ConfidentialTokenBurn.Admission.hashes,
    ``ConfidentialTokenBurn.Admission.writes,
    ``ConfidentialTokenBurn.RecoverGuards.ready,
    ``ConfidentialTokenBurn.RecoverCurve.computed,
    ``ConfidentialTokenBurn.RecoverValidation.validated,
    ``ConfidentialTokenBurn.Reconstruct.prepared,
    ``ConfidentialTokenBurn.Reconstruct.successor,
    ``ConfidentialTokenBurn.Reconstruct.invert,
    ``ConfidentialTokenBurn.Reconstruct.iff_prepared,
    ``ConfidentialTokenBurn.ForwardPrefix.run,
    ``ConfidentialTokenBurn.ForwardPrefix.augmented,
    ``ConfidentialTokenBurn.ForwardSuffix.run,
    ``ConfidentialTokenBurn.ForwardChecks.of_suffix,
    ``ConfidentialTokenBurn.ForwardInputs.canonical,
    ``ConfidentialTokenBurn.ForwardInputs.validated,
    ``ConfidentialTokenBurn.ForwardOutputs.evaluated,
    ``ConfidentialTokenBurn.ForwardRecords.recover,
    ``ConfidentialTokenBurn.ForwardWrites.finish,
    ``ConfidentialTokenBurn.ForwardEffects.returned,
    ``ConfidentialTokenBurn.ForwardEffects.run,
    ``ConfidentialTokenBurn.Soundness.evaluated,
    ``ConfidentialTokenBurn.Soundness.disclosure,
    ``ConfidentialTokenBurn.Soundness.execute,
    ``ConfidentialTokenBurn.Soundness.native_to_source,
    ``ConfidentialTokenBurn.Soundness.iff_source,
    ``ConfidentialTokenBurn.HistorySoundness.iff_source,
    ``ConfidentialTokenBurnFrom.NativeSupply.exact_debit,
    ``ConfidentialTokenBurnFrom.NativeSupply.preserves,
    ``ConfidentialTokenBurnFrom.NativeSupply.source_complete,
    ``ConfidentialTokenBurnFrom.NativeSupply.evaluate_suffix,
    ``ConfidentialTokenBurnFrom.NativeSupply.source_to_decoded_write,
    ``ConfidentialTokenBurnFrom.NativeEscrow.evaluate_write,
    ``ConfidentialTokenBurnFrom.NativeEscrow.write_run,
    ``ConfidentialTokenBurnFrom.NativeEscrow.execute_suffix,
    ``ConfidentialTokenBurnFrom.NativeEscrow.escrow_groups,
    ``ConfidentialTokenBurnFrom.NativeEscrow.checked_suffix,
    ``ConfidentialTokenBurnFrom.NativeEscrow.produced_fields,
    ``ConfidentialTokenBurnFrom.SpendEpoch.run,
    ``ConfidentialTokenBurnFrom.SpendEpoch.evaluate_ops,
    ``ConfidentialTokenBurnFrom.SpendEpoch.epochs,
    ``ConfidentialTokenBurnFrom.SpendEpoch.groups,
    ``ConfidentialTokenBurnFrom.SpendEpoch.checked,
    ``ConfidentialTokenBurnFrom.EpochInit.probe_run,
    ``ConfidentialTokenBurnFrom.EpochInit.prepared,
    ``ConfidentialTokenBurnFrom.EpochInit.evaluate_prepare,
    ``ConfidentialTokenBurnFrom.EpochInit.checked,
    ``ConfidentialTokenBurnFrom.EpochInit.activity,
    ``ConfidentialTokenBurnFrom.EpochInit.groups,
    ``ConfidentialTokenBurnFrom.EpochInit.checked_suffix,
    ``ConfidentialTokenBurnFrom.EpochInit.skips,
    ``ConfidentialTokenBurnFrom.EpochOwner.probe_run,
    ``ConfidentialTokenBurnFrom.EpochOwner.prepared,
    ``ConfidentialTokenBurnFrom.EpochOwner.evaluate_prepare,
    ``ConfidentialTokenBurnFrom.EpochOwner.activity,
    ``ConfidentialTokenBurnFrom.EpochOwner.groups,
    ``ConfidentialTokenBurnFrom.EpochOwner.skips,
    ``ConfidentialTokenBurnFrom.EpochOwner.checked_suffix,
    ``ConfidentialTokenBurnFrom.burnFrom_stored_record,
    ``ConfidentialTokenBurnFrom.EscrowRead.run_iff,
    ``ConfidentialTokenBurnFrom.EscrowRead.evaluate_read,
    ``ConfidentialTokenBurnFrom.EscrowRead.required,
    ``ConfidentialTokenBurnFrom.EscrowRead.groups,
    ``ConfidentialTokenBurnFrom.EscrowRead.source_read,
    ``ConfidentialTokenBurnFrom.EscrowRead.prepend_iff,
    ``ConfidentialTokenBurnFrom.EscrowRead.checked_suffix,
    ``ConfidentialTokenBurnFrom.Streams.lengths,
    ``ConfidentialTokenBurnFrom.Streams.slices,
    ``ConfidentialTokenBurnFrom.Streams.declaration_order,
    ``ConfidentialTokenBurnFrom.Streams.bound_iff,
    ``ConfidentialTokenBurnFrom.Streams.bind_all,
    ``ConfidentialTokenBurnFrom.Streams.read_from_stream,
    ``ConfidentialTokenBurnFrom.Streams.epoch_and_debit,
    ``ConfidentialTokenBurnFrom.Registration.run_iff,
    ``ConfidentialTokenBurnFrom.Registration.evaluate_reads,
    ``ConfidentialTokenBurnFrom.Registration.bind_inputs,
    ``ConfidentialTokenBurnFrom.Registration.required,
    ``ConfidentialTokenBurnFrom.Registration.groups,
    ``ConfidentialTokenBurnFrom.Registration.source_initialized,
    ``ConfidentialTokenBurnFrom.Registration.source_keys,
    ``ConfidentialTokenBurnFrom.Registration.source_iff,
    ``ConfidentialTokenBurnFrom.Registration.checked,
    ``ConfidentialTokenBurnFrom.Arguments.run,
    ``ConfidentialTokenBurnFrom.Arguments.coordinate_agreement,
    ``ConfidentialTokenBurnFrom.Arguments.groups,
    ``ConfidentialTokenBurnFrom.Arguments.evaluate_args,
    ``ConfidentialTokenBurnFrom.ImpactRun.supply_eval,
    ``ConfidentialTokenBurnFrom.ImpactRun.checked,
    ``ConfidentialTokenBurnFrom.FullCircuit.check_sound,
    ``ConfidentialTokenBurnFrom.FullCircuit.derive,
    ``ConfidentialTokenBurnFrom.FullCircuit.observations,
    ``ConfidentialTokenBurnFrom.FullCircuit.caller_return,
    ``ConfidentialTokenBurnFrom.NativeOpening.check_sound,
    ``ConfidentialTokenBurnFrom.NativeOpening.decrypt,
    ``ConfidentialTokenBurnFrom.NativeOpening.debit_agreement,
    ``ConfidentialTokenBurnFrom.NativeRecord.check_sound,
    ``ConfidentialTokenBurnFrom.NativeRecord.registered_keys,
    ``ConfidentialTokenBurnFrom.NativeRecord.record_points,
    ``ConfidentialTokenBurnFrom.NativeRecord.stored_debit,
    ``ConfidentialTokenBurnFrom.NativeOwner.check_sound,
    ``ConfidentialTokenBurnFrom.NativeOwner.owner_delta,
    ``ConfidentialTokenBurnFrom.NativeOwner.copies_agree,
    ``ConfidentialTokenBurnFrom.NativeMemo.check_sound,
    ``ConfidentialTokenBurnFrom.NativeMemo.derive,
    ``ConfidentialTokenBurnFrom.NativeBytes.Block.packed,
    ``ConfidentialTokenBurnFrom.NativeBytes.ordered,
    ``ConfidentialTokenBurnFrom.NativeBytes.check_sound,
    ``ConfidentialTokenBurnFrom.NativeDerivation.check_sound,
    ``ConfidentialTokenBurnFrom.NativeDerivation.caller,
    ``ConfidentialTokenBurnFrom.NativeDerivation.opening_secret,
    ``ConfidentialTokenBurnFrom.NativeDerivation.randomizers,
    ``ConfidentialTokenBurnFrom.NativeProgram.check_sound,
    ``ConfidentialTokenBurnFrom.NativeProgram.checked_burn,
    ``ConfidentialTokenBurnFrom.PrivateInputs.installed,
    ``ConfidentialTokenBurnFrom.PrivateInputs.frame,
    ``ConfidentialTokenBurnFrom.PrivateInputs.HasBlock.packing,
    ``ConfidentialTokenBurnFrom.PrivateTape.packed,
    ``ConfidentialTokenBurnFrom.PrivateTape.private_order,
    ``ConfidentialTokenBurnFrom.PrivateTape.check_sound,
    ``ConfidentialTokenBurnFrom.PrivateTape.construct,
    ``ConfidentialTokenBurnFrom.DebitWitness.built,
    ``ConfidentialTokenBurnFrom.DebitWitness.necessary,
    ``ConfidentialTokenBurnFrom.DebitWitness.sufficient,
    ``ConfidentialTokenBurnFrom.DebitWitness.check_sound,
    ``ConfidentialTokenBurnFrom.DebitWitness.construct_iff,
    ``ConfidentialTokenBurnFrom.DebitWitness.differences,
    ``ConfidentialTokenBurnFrom.CallerWitness.built,
    ``ConfidentialTokenBurnFrom.CallerWitness.constraints,
    ``ConfidentialTokenBurnFrom.CallerWitness.check_sound,
    ``ConfidentialTokenBurnFrom.CallerWitness.construct_iff,
    ``ConfidentialTokenBurnFrom.CallerWitness.resolve_iff,
    ``ConfidentialTokenBurnFrom.CallerBinding.limbs_injective,
    ``ConfidentialTokenBurnFrom.CallerBinding.agreement_iff,
    ``ConfidentialTokenBurnFrom.CallerBinding.public_iff,
    ``ConfidentialTokenBurnFrom.CallerBinding.agrees_iff,
    ``ConfidentialTokenBurnFrom.CallerBinding.checked_caller,
    ``ConfidentialTokenBurnFrom.EpochWitness.built,
    ``ConfidentialTokenBurnFrom.EpochWitness.epoch_iff,
    ``ConfidentialTokenBurnFrom.EpochWitness.encoding,
    ``ConfidentialTokenBurnFrom.EpochWitness.check_sound,
    ``ConfidentialTokenBurnFrom.EpochWitness.construct_iff,
    ``ConfidentialTokenBurnFrom.CounterSetup.built,
    ``ConfidentialTokenBurnFrom.CounterSetup.owner_checks,
    ``ConfidentialTokenBurnFrom.CounterSetup.spender_checks,
    ``ConfidentialTokenBurnFrom.CounterSetup.addresses,
    ``ConfidentialTokenBurnFrom.CounterSetup.check_sound,
    ``ConfidentialTokenBurnFrom.CounterSetup.construct_iff,
    ``ConfidentialTokenBurnFrom.CounterSetup.flags,
    ``ConfidentialTokenBurnFrom.LedgerCounter.resolve_iff,
    ``ConfidentialTokenBurnFrom.LedgerCounter.checked,
    ``ConfidentialTokenBurnFrom.LedgerCounter.supply_iff,
    ``ConfidentialTokenBurnFrom.LedgerCounter.ledger_inputs,
    ``ConfidentialTokenBurnFrom.RecordInputs.built,
    ``ConfidentialTokenBurnFrom.RecordCircuit.stored_values,
    ``ConfidentialTokenBurnFrom.RecordCircuit.check_sound,
    ``ConfidentialTokenBurnFrom.RecordCircuit.constraints,
    ``ConfidentialTokenBurnFrom.RecordCircuit.construct_iff,
    ``ConfidentialTokenBurnFrom.LedgerRecord.resolve_iff,
    ``ConfidentialTokenBurnFrom.LedgerRecord.wires,
    ``ConfidentialTokenBurnFrom.Randomizers.assigned,
    ``ConfidentialTokenBurnFrom.Randomizers.resolved,
    ``ConfidentialTokenBurnFrom.Randomizers.derive,
    ``ConfidentialTokenBurnFrom.Randomizers.check_sound,
    ``ConfidentialTokenBurnFrom.Randomizers.construct_iff,
    ``ConfidentialTokenBurnFrom.CurveWitness.calls,
    ``ConfidentialTokenBurnFrom.CurveWitness.validated,
    ``ConfidentialTokenBurnFrom.CurveWitness.built,
    ``ConfidentialTokenBurnFrom.CurveCircuit.operations_hold,
    ``ConfidentialTokenBurnFrom.CurveCircuit.amounts_hold,
    ``ConfidentialTokenBurnFrom.CurveCircuit.comparisons_hold,
    ``ConfidentialTokenBurnFrom.CurveCircuit.coordinates_hold,
    ``ConfidentialTokenBurnFrom.CurveCircuit.messages_hold,
    ``ConfidentialTokenBurnFrom.CurveCircuit.check_sound,
    ``ConfidentialTokenBurnFrom.CurveCircuit.constraints_iff,
    ``ConfidentialTokenBurnFrom.CurveCircuit.construct_iff,
    ``ConfidentialTokenBurnFrom.CurveCircuit.reject_opening,
    ``ConfidentialTokenBurnFrom.CompleteWitness.keys_iff,
    ``ConfidentialTokenBurnFrom.CompleteWitness.read_sound,
    ``ConfidentialTokenBurnFrom.CompleteWitness.prepared,
    ``ConfidentialTokenBurnFrom.CompleteWitness.ledger_iff,
    ``ConfidentialTokenBurnFrom.CompleteWitness.debit,
    ``ConfidentialTokenBurnFrom.SourceArguments.check_iff,
    ``ConfidentialTokenBurnFrom.SourceArguments.self_check,
    ``ConfidentialTokenBurnFrom.SourceArguments.agreement,
    ``ConfidentialTokenBurnFrom.SourceArguments.transcript,
    ``ConfidentialTokenBurnFrom.SourceArguments.reject_shadow,
    ``ConfidentialTokenBurnFrom.SourceEncoding.lookup,
    ``ConfidentialTokenBurnFrom.SourceEncoding.packed,
    ``ConfidentialTokenBurnFrom.SourceEncoding.registration,
    ``ConfidentialTokenBurnFrom.SourceEncoding.escrow_path,
    ``ConfidentialTokenBurnFrom.SourceEncoding.sound,
    ``ConfidentialTokenBurnFrom.SourceEncoding.counter_source,
    ``ConfidentialTokenBurnFrom.SourceEncoding.source_iff,
    ``ConfidentialTokenBurnFrom.SourceRun.source_bounds,
    ``ConfidentialTokenBurnFrom.SourceRun.circuit_iff,
    ``ConfidentialTokenBurnFrom.SourceRun.input_record,
    ``ConfidentialTokenBurnFrom.EpochTrace.shape,
    ``ConfidentialTokenBurnFrom.EpochTrace.extract,
    ``ConfidentialTokenBurnFrom.EpochInitialization.parent,
    ``ConfidentialTokenBurnFrom.EpochInitialization.child,
    ``ConfidentialTokenBurnFrom.EpochSuccess.incremented,
    ``ConfidentialTokenBurnFrom.EpochSuccess.fetched,
    ``ConfidentialTokenBurnFrom.EpochSuccess.advance,
    ``ConfidentialTokenBurnFrom.EpochSuccess.stale,
    ``ConfidentialTokenBurnFrom.EpochSuccess.source_counter,
    ``ConfidentialTokenBurnFrom.EpochSuccess.source_complete,
    ``ConfidentialTokenBurnFrom.EpochHistory.requested,
    ``ConfidentialTokenBurnFrom.EpochHistory.step,
    ``ConfidentialTokenBurnFrom.EpochHistory.replay_rejected,
    ``ConfidentialTokenBurnFrom.EpochHistory.history,
    ``ConfidentialTokenBurnFrom.EpochHistory.exhausted,
    ``ConfidentialTokenBurnFrom.ImpactOperands.matches_iff,
    ``ConfidentialTokenBurnFrom.ImpactOperands.result_wires,
    ``ConfidentialTokenBurnFrom.ImpactOperands.call_check,
    ``ConfidentialTokenBurnFrom.ImpactOperands.old_record,
    ``ConfidentialTokenBurnFrom.ImpactOperands.new_record,
    ``ConfidentialTokenBurnFrom.ImpactOperands.construct,
    ``ConfidentialTokenBurnFrom.SourceImpact.execute,
    ``ConfidentialTokenBurnFrom.StoredWrite.at_write,
    ``ConfidentialTokenBurnFrom.StoredWrite.source_write,
    ``ConfidentialTokenBurnFrom.Successor.changed,
    ``ConfidentialTokenBurnFrom.Successor.source_agreement,
    ``ConfidentialTokenBurnFrom.ImpactBytes.sound,
    ``ConfidentialTokenBurnFrom.ImpactGuards.passed,
    ``ConfidentialTokenBurnFrom.ImpactArtifact.checked_execution,
    ``ConfidentialTokenBurnFrom.EscrowFrame.preserved,
    ``ConfidentialTokenBurnFrom.SourceReturns.matches_results,
    ``ConfidentialTokenBurnFrom.SourceScalars.derived,
    ``ConfidentialTokenBurnFrom.SourceSeed.scalars,
    ``ConfidentialTokenBurnFrom.SourceKeys.points,
    ``ConfidentialTokenBurnFrom.SourceCurve.computed,
    ``ConfidentialTokenBurnFrom.SourceArtifact.source_results,
    ``ConfidentialTokenBurnFrom.SourceArtifact.checked_execution,
    ``ConfidentialTokenBurnFrom.MapUpdate.tree_write,
    ``ConfidentialTokenBurnFrom.MapUpdate.counter_value,
    ``ConfidentialTokenBurnFrom.EncodedEscrow.full_map,
    ``ConfidentialTokenBurnFrom.SourceFrame.preserved,
    ``ConfidentialTokenBurnFrom.EpochSuccess.ordered_advance,
    ``ConfidentialTokenBurnFrom.EncodedCounter.full_map,
    ``ConfidentialTokenBurnFrom.FullSuccessor.checked_execution,
    ``ConfidentialTokenBurnFrom.SourcePrepare.of_circuit,
    ``ConfidentialTokenBurnFrom.Forward.prepared,
    ``ConfidentialTokenBurnFrom.Forward.checked_execution,
    ``ConfidentialTokenBurnFrom.Recover.recover,
    ``ConfidentialTokenBurnFrom.Recover.loaded,
    ``ConfidentialTokenBurnFrom.Recover.reconstructed,
    ``ConfidentialTokenBurnFrom.TotalOutputs.circuit,
    ``ConfidentialTokenBurnFrom.TotalEffects.run,
    ``ConfidentialTokenBurnFrom.Soundness.execute,
    ``ConfidentialTokenBurnFrom.Soundness.native_to_source,
    ``ConfidentialTokenBurnFrom.Exact.iff_source,
    ``ConfidentialTokenNative.tied_groups,
    ``ConfidentialTokenNative.effect_ran,
    ``ConfidentialTokenNative.returns_sound,
    ``ConfidentialTokenNative.call_ran,
    ``ConfidentialTokenNative.to_accepted,
    ``ConfidentialTokenNative.to_called,
    ``ConfidentialTokenNative.iff_source,
    ``ConfidentialTokenNative.constraints_suffice,
    ``ConfidentialTokenApprove.Native.source_to_native,
    ``ConfidentialTokenApprove.Native.native_to_source,
    ``ConfidentialTokenApprove.Native.iff_source,
    ``ConfidentialTokenTransfer.Native.source_to_native,
    ``ConfidentialTokenTransfer.Native.native_to_source,
    ``ConfidentialTokenTransfer.Native.iff_source,
    ``ConfidentialTokenRegister.Native.source_to_native,
    ``ConfidentialTokenRegister.Native.native_to_source,
    ``ConfidentialTokenRegister.Native.iff_source,
    ``ConfidentialTokenSweep.Native.source_to_native,
    ``ConfidentialTokenSweep.Native.native_to_source,
    ``ConfidentialTokenSweep.Native.iff_source,
    ``ConfidentialTokenTransferFrom.Native.source_to_native,
    ``ConfidentialTokenTransferFrom.Native.native_to_source,
    ``ConfidentialTokenTransferFrom.Native.iff_source,
    ``ConfidentialTokenMove.Native.source_to_native,
    ``ConfidentialTokenMove.Native.native_to_source,
    ``ConfidentialTokenMove.Native.iff_source,
    ``ConfidentialTokenClearMemos.Native.source_to_native,
    ``ConfidentialTokenClearMemos.Native.native_to_source,
    ``ConfidentialTokenClearMemos.Native.iff_source,
    ``ConfidentialTokenBurn.Native.source_to_native,
    ``ConfidentialTokenBurn.Native.native_to_source,
    ``ConfidentialTokenBurn.Native.iff_source,
    ``ConfidentialTokenBurnFrom.Native.source_to_native,
    ``ConfidentialTokenBurnFrom.Native.native_to_source,
    ``ConfidentialTokenBurnFrom.Native.iff_source,
    ``ConfidentialTokenReads.Native.totalSupply,
    ``ConfidentialTokenReads.Native.isRegistered,
    ``ConfidentialTokenReads.Native.balanceOf,
    ``ConfidentialTokenReads.Native.pendingOf,
    ``ConfidentialTokenReads.Native.computeAccountId,
    ``ConfidentialTokenReads.Native.allowance,
    ``ConfidentialTokenBurnFrom.ArtifactHistory.replay,
    ``ConfidentialTokenBurnFrom.ArtifactRetry.required,
    ``ConfidentialTokenBurnFrom.ArtifactRetry.rejected,
    ``ConfidentialTokenTotalSupplyNative.native_complete,
    ``ConfidentialTokenTotalSupplyNative.complete_for_encoded_state,
    ``ConfidentialTokenTotalSupplyNative.stale_slot_value_rejected,
    ``ConfidentialTokenOutputFrame.input_unshadowed,
    ``ConfidentialTokenBurn.burn_prefix_preserves, ``ConfidentialTokenBurn.burn_operations,
    ``ConfidentialTokenBurn.burn_subtract, ``ConfidentialTokenBurn.burn_decreases_supply,
    ``ConfidentialTokenBurn.burn_underflow_no_successor,
    ``ConfidentialTokenBurn.debit_constraints, ``ConfidentialTokenBurn.burn_circuit_debit,
    ``ConfidentialTokenBurn.burn_projections, ``ConfidentialTokenBurn.burn_checked_records,
    ``ConfidentialTokenBurn.burn_written_ciphertext,
    ``ConfidentialTokenBurn.burn_debit_matches_supply,
    ``ConfidentialTokenBurn.burn_overspend_no_successor,
    ``ConfidentialTokenBurnFrom.burnFrom_operations,
    ``ConfidentialTokenBurnFrom.burnFrom_subtract,
    ``ConfidentialTokenBurnFrom.burnFrom_decreases_supply,
    ``ConfidentialTokenBurnFrom.burnFrom_underflow_no_successor,
    ``ConfidentialTokenBurnFrom.identity_constraint,
    ``ConfidentialTokenBurnFrom.burnFrom_account_hash,
    ``ConfidentialTokenBurnFrom.burnFrom_returns_spender,
    ``ConfidentialTokenBurnFrom.burnFrom_checked_key,
    ``ConfidentialTokenBurnFrom.burnFrom_registered_spender_key,
    ``ConfidentialTokenBurnFrom.burnFrom_encryption_key,
    ``ConfidentialTokenBurnFrom.burnFrom_spender_binding,
    ``ConfidentialTokenBurnFrom.burnFrom_bound_supply,
    ``ConfidentialTokenBurnFrom.wrong_account_no_successor,
    ``ConfidentialTokenBurnFrom.wrong_key_no_successor,
    ``ConfidentialTokenBurnFrom.burnFrom_witness_limit,
    ``ConfidentialTokenBurnFrom.burnFrom_checked_decrease,
    ``ConfidentialTokenBurnFrom.escrow_overspend_no_successor,
    ``ConfidentialTokenBurn.decrypt_checked_points,
    ``ConfidentialTokenBurnFrom.decrypt_equality,
    ``ConfidentialTokenBurnFrom.burnFrom_opening_inputs,
    ``ConfidentialTokenBurnFrom.burnFrom_opening,
    ``ConfidentialTokenBurnFrom.burnFrom_remainder,
    ``ConfidentialTokenBurnFrom.burnFrom_spender_outputs,
    ``ConfidentialTokenBurnFrom.burnFrom_circuit_debit,
    ``ConfidentialTokenBurnFrom.burnFrom_spender_debit_matches_supply,
    ``ConfidentialTokenBurnFrom.escrow_path_eval,
    ``ConfidentialTokenBurnFrom.burnFrom_owner_input,
    ``ConfidentialTokenBurnFrom.burnFrom_checked_escrow,
    ``ConfidentialTokenBurnFrom.burnFrom_write_frame,
    ``ConfidentialTokenBurnFrom.burnFrom_write_shape,
    ``ConfidentialTokenBurnFrom.burnFrom_write_escrow,
    ``ConfidentialTokenBurnFrom.burnFrom_written_escrow,
    ``ConfidentialTokenBurnFrom.wrong_escrow_no_successor,
    ``ConfidentialTokenBurnFrom.burnFrom_registered_owner_key,
    ``ConfidentialTokenBurnFrom.burnFrom_checked_owner_escrow,
    ``ConfidentialTokenBurnFrom.burnFrom_owner_delta,
    ``ConfidentialTokenBurnFrom.burnFrom_owner_outputs,
    ``ConfidentialTokenBurnFrom.owner_agreement_iff,
    ``ConfidentialTokenBurnFrom.burnFrom_escrow_debit_matches_supply,
    ``ConfidentialTokenApprove.approve_source,
    ``ConfidentialTokenApprove.approve_operations,
    ``ConfidentialTokenApprove.approval_ids,
    ``ConfidentialTokenApprove.approve_registered_keys,
    ``ConfidentialTokenApprove.approval_owner_key_exists,
    ``ConfidentialTokenApprove.approval_encrypts_value,
    ``ConfidentialTokenApprove.approval_trace,
    ``ConfidentialTokenApprove.approval_coordinates,
    ``ConfidentialTokenApprove.approve_write_shape,
    ``ConfidentialTokenApprove.approve_write_escrow,
    ``ConfidentialTokenApprove.approve_written_escrow,
    ``ConfidentialTokenApprove.approve_establishes_agreement,
    ``ConfidentialTokenApprove.approve_frame,
    ``ConfidentialTokenApprove.approve_then_burn,
    ``ConfidentialTokenApprove.approve_burn_history,
    ``ConfidentialTokenApprove.invalid_next_burn,
    ``ConfidentialTokenEscrowMemo.memo_trace,
    ``ConfidentialTokenEscrowMemo.readMemo_recovers,
    ``ConfidentialTokenApprove.write_owner_memo,
    ``ConfidentialTokenApprove.approval_memo_outputs,
    ``ConfidentialTokenApprove.approve_written_memo,
    ``ConfidentialTokenApprove.approve_memo_agreement,
    ``ConfidentialTokenApprove.approve_memo_opens,
    ``ConfidentialTokenBurnFrom.burnFrom_memo_outputs,
    ``ConfidentialTokenBurnFrom.burnFrom_written_memo,
    ``ConfidentialTokenBurnFrom.burnFrom_memo,
    ``ConfidentialTokenApprove.approve_burn_memos,
    ``ConfidentialTokenApprove.escrow_history_memos,
    ``ConfidentialTokenApprove.Intervening.preserves,
    ``ConfidentialTokenApprove.changed_amount_excludes_old_memo,
    ``ConfidentialTokenApprove.escrow_history_conservation,
    ``ConfidentialTokenApprove.EscrowExample.conserved,
    ``ConfidentialTokenApprove.mixed_replacement_rejected,
    ``ConfidentialTokenApprove.approval_refund_inputs,
    ``ConfidentialTokenApprove.approval_liquid_decryptions,
    ``ConfidentialTokenApprove.approval_balance_coordinates,
    ``ConfidentialTokenApprove.approve_spendable_before,
    ``ConfidentialTokenApprove.approve_spendable_after,
    ``ConfidentialTokenApprove.approve_previous_owner,
    ``ConfidentialTokenApprove.approve_conserves,
    ``ConfidentialTokenApprove.ApprovalAccounting.exact_amounts,
    ``ConfidentialTokenApprove.approval_overspend_no_successor,
    ``ConfidentialTokenBurnFrom.burnFrom_frame,
    ``ConfidentialTokenApprove.approve_burn_replace,
    ``ConfidentialTokenApprove.replace_after_burns,
    ``ConfidentialTokenApprove.incorrect_refund_rejected,
    ``ConfidentialTokenApprove.stale_refund_no_successor,
    ``transfer_preserves_supply, ``circuit_no_overspend,
    ``transfer_written_ciphertexts, ``transfer_error_no_successor,
    ``successful_memo_source_trace, ``transfer_memo_from_entering,
    ``successful_epoch_source_trace, ``transfer_epoch_from_entering,
    ``registered_sender_key_from_source, ``successful_transfer_conserves_authenticated]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    logInfo m!"{root} axioms: {axioms}"
    for name in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unapproved axiom {name} in {root}"
EOF
isolated_lean --root="$scratch" "$scratch/Axioms.lean"
(
  cd "$scratch/artifacts"
  shasum -a 256 OpenZeppelinPort.ConfidentialToken.{registerWithKey,sweep,approve,transfer,_move,transferFrom}.{zkir,impact.json,witness.control.json} \
    OpenZeppelinPort.ConfidentialToken.{clearMemos,burn,burnFrom}.{zkir,impact.json,witness.control.json} \
    OpenZeppelinPort.ConfidentialToken.{totalSupply,isRegistered,balanceOf,pendingOf}.{zkir,impact.json} \
    OpenZeppelinPort.ConfidentialToken.{computeAccountId,allowance}.{zkir,impact.json}
)

# The full Rust history embeds fixtures relative to the driver at compile time.
# Supply only the fresh artifacts. Share sources and the existing Cargo cache.
runtime="$scratch/runtime"
mkdir -p "$runtime/tests/fixtures/confidential-token"
cp runtime/Cargo.toml runtime/Cargo.lock "$runtime/"
cat runtime/tests/confidential_token.rs scripts/proofs/native/{approve,burn,burn_from,burn_from_proof,calls}.rs > "$runtime/tests/token_current.rs"
for part in src web examples vendor; do
  ln -s "$PWD/runtime/$part" "$runtime/$part"
done
ln -s "$PWD/runtime/tests/common" "$runtime/tests/common"
ln -s "$scratch/artifacts" "$runtime/tests/fixtures/confidential-token/321"
run_case() {
  local case_name=$1
  shift
  NOCTIUM_TRANSFER_ARTIFACTS="$scratch/artifacts" cargo +1.100.0 test \
    --manifest-path "$runtime/Cargo.toml" --locked --offline \
    --test token_current \
    "$case_name" -- --exact "$@" | tee "$scratch/native.log"
  grep -Fxq "test $case_name ... ok" "$scratch/native.log"
  grep -q '^test result: ok\. 1 passed; 0 failed;' "$scratch/native.log"
}
run_case confidential_token_transfer_native_observation --ignored
run_case confidential_token_registration_pending_sweep_and_transfer_use_native_relations
NOCTIUM_DIRECT_BURN_FIXTURE="$scratch/direct-burn.json" \
  run_case direct_burn_checks_spendable_amount_against_larger_supply
mkdir -p "$scratch/oleans/scripts/proofs"
isolated_lean -o "$scratch/oleans/scripts/proofs/BurnOracle.olean" scripts/proofs/BurnOracle.lean
isolated_lean --run scripts/proofs/DirectBurnNative.lean "$scratch/direct-burn.json" "$scratch/artifacts"
run_case approval_initializes_both_escrow_copies
NOCTIUM_BURN_FROM_FIXTURE="$scratch/burn-from.json" \
  run_case delegated_burn_checks_spender_escrow_and_supply --nocapture
grep -Fxq 'burnFrom K16 verified: supply 10, 0 skipped groups' "$scratch/native.log"
grep -Fxq 'burnFrom K16 verified: supply 7, 9 skipped groups' "$scratch/native.log"
grep -Fxq 'burnFrom: two attached proofs verified under one intent' "$scratch/native.log"
isolated_lean --run scripts/proofs/BurnFromNative.lean "$scratch/burn-from.json" "$scratch/artifacts"
isolated_lean -o "$scratch/oleans/scripts/proofs/TokenCallOracle.olean" \
  scripts/proofs/TokenCallOracle.lean
NOCTIUM_PROVED_APPROVE_FIXTURE="$scratch/approve.json" \
  run_case approvals_match_their_source_calls
NOCTIUM_PROVED_TRANSFER_FIXTURE="$scratch/transfer.json" \
  run_case transfers_match_their_source_calls
NOCTIUM_PROVED_REGISTER_FIXTURE="$scratch/registerWithKey.json" \
  run_case registrations_match_their_source_calls
NOCTIUM_PROVED_SWEEP_FIXTURE="$scratch/sweep.json" \
  run_case sweeps_match_their_source_calls
NOCTIUM_PROVED_TRANSFER_FROM_FIXTURE="$scratch/transferFrom.json" \
  run_case delegated_transfers_match_their_source_calls
NOCTIUM_PROVED_MOVE_FIXTURE="$scratch/_move.json" \
  run_case moves_match_their_source_calls
NOCTIUM_PROVED_CLEAR_MEMOS_FIXTURE="$scratch/clearMemos.json" \
  run_case memo_clears_match_their_source_calls
NOCTIUM_PROVED_BURN_FIXTURE="$scratch/burn.json" \
  run_case burns_match_their_source_calls
NOCTIUM_PROVED_BURN_FROM_FIXTURE="$scratch/burnFrom.json" \
  run_case delegated_burns_match_their_source_calls
NOCTIUM_PROVED_READS_FIXTURE="$scratch/reads.json" \
  run_case reads_match_their_source_calls
for entry in approve transfer registerWithKey sweep transferFrom _move clearMemos burn burnFrom; do
  isolated_lean --run scripts/proofs/TokenCallNative.lean "$entry" "$scratch/$entry.json" \
    "$scratch/artifacts"
done
for entry in totalSupply isRegistered balanceOf pendingOf computeAccountId allowance; do
  isolated_lean --run scripts/proofs/TokenCallNative.lean "$entry" "$scratch/reads.json" \
    "$scratch/artifacts"
done
