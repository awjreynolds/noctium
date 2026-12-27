#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/mint.XXXXXX")"
trap 'rm -rf "$scratch"' EXIT
roots=(proofs.StoredOperands proofs.ConfidentialTokenPlanState examples.openzeppelin.ConfidentialToken examples.openzeppelin.ConfidentialTokenComposition)
for part in Supply Comparison Guarded Frame Effects Examples Circuit Run Inputs AccountFrame \
    Pending Memo History RunExamples Observer Decryption Operation Witness \
    NativeSupply NativeImpact NativeBridge Relation NativeMeaning ImpactPlan Agreement HistoryExamples \
    Assignment Candidate NativeCredit NativeGuards NativeSeed NativeBalance NativeMemo \
    NativeReads ImpactExecution ImpactGroups Transcript Cap Layout SourceInputs \
    BalanceConstruction MemoConstruction SourceConstraints ConstraintControls \
    PrefixConstruction OutputAgreement Soundness ImpactMachine LedgerControls Branches ReplayWitness \
    Oracles InputCompleteness SeedCompleteness GuardCompleteness CreditCompleteness \
    MemoTrace MemoCompleteness MemoRows Install Completeness \
    MachineTrace MachineLaws PlanEvaluation GroupAgreement ProcessorTranscript RootEncoding Updates PostEncoding Preservation \
    Caller Pair JointCredit Admission PairExamples Release FailureRelease PairRelease \
    ProcessorScalar ProcessorTyped ProcessorStepSound ProcessorRun ProcessorWhole ProcessorSound \
    ProcessorOperation RustImpactRefinement RustImpactCompleteness CompilerImpact; do
  roots+=("proofs.ConfidentialTokenMint$part")
done
# Preserve synchronous elaboration within each module. Independent modules
# share the bounded worker pool used for the processor histories.
source scripts/proofs/mint-source-closure.sh --sync-elab "${roots[@]}"
printf '%s\n' "${roots[@]}" | tr '.' '/' | sed 's/$/.lean/' | LC_ALL=C sort > "$scratch/expected"
LC_ALL=C sort "$scratch/local-order" > "$scratch/actual"
diff -u "$scratch/expected" "$scratch/actual"

emit_mint() {
  local output=$1
  shift
  isolated_lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
    --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
    --emit ledger --emit witness "$@" --output "$output"
  python3 -B scripts/proofs/check-confidential-token-mint.py --artifacts "$output"
}
emit_mint "$scratch/artifacts"
emit_mint "$scratch/comparison" --dedup-range-checks
isolated_lean --run scripts/proofs/ConfidentialTokenMintReplay.lean \
  "$scratch/artifacts/OpenZeppelinPort.ConfidentialToken.mint" \
  "$scratch/comparison/OpenZeppelinPort.ConfidentialToken.mint"
