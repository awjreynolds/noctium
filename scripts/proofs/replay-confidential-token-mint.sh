#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/mint.XXXXXX")"
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch"/{examples/openzeppelin,proofs}

lake build Noctium:shared Noctium.Verification.AtomicPair Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Semantics \
  Noctium.Verification.GuardedSourceEffects \
  Noctium.Verification.NativeRelationJson Noctium.Verification.NativeState \
  Noctium.Verification.ArtifactBytes Noctium.Verification.ImpactScheduleComparison
# Put the fresh proof modules ahead of any previous in-tree builds.
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
replay() {
  lean -D Elab.async=false -o "$scratch/$1.olean" "$1.lean"
}
replay examples/openzeppelin/ConfidentialToken
replay examples/openzeppelin/ConfidentialTokenComposition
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
  replay "proofs/ConfidentialTokenMint$part"
done

emit_mint() {
  local output=$1
  shift
  lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness "$@" --output "$output"
  python3 -B scripts/proofs/check-confidential-token-mint.py --artifacts "$output"
}
emit_mint "$scratch/artifacts"
emit_mint "$scratch/comparison" --dedup-range-checks
lean --run scripts/proofs/ConfidentialTokenMintReplay.lean \
  "$scratch/artifacts/OpenZeppelinPort.ConfidentialToken.mint" \
  "$scratch/comparison/OpenZeppelinPort.ConfidentialToken.mint"
