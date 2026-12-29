#!/usr/bin/env bash
# Replay the SDK boundary proofs in private scratch. Only the report goes to stdout.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/sdk-boundaries.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
{
  lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Verification \
    Noctium.TypeScriptBinding Noctium.Witness.Semantics \
    Noctium.Verification.ImpactDecimal Noctium.Verification.ImpactCallStatement \
    Noctium.Verification.ImpactStatementScalar Noctium.Verification.ImpactScheduleComparison \
    Noctium.Verification.NativeRelationJson Noctium.Verification.GenericStateExportAudit
  exporter=$(lake env which leanexport)
  mkdir -p "$scratch/imports/proofs" "$scratch/imports/contracts"
  export LEAN_PATH
  LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
  flags=(-DElab.async=false -DwarningAsError=true)
  for module in contracts/WitnessSource proofs/SDK{Journal,Recovery,Finality,ReceiptIdentity,ApprovalIdentity,DeploymentReceipt} \
      proofs/SDKScalar{Policy,Source,Verification,Relation,Impact,Bridge,Operation,Reconstruction,Statement,Control,Finality} \
      proofs/SDK{Persistence,PersistenceDriver,SubmissionRace,CommitRecovery,CompetingAttempts,RetryObserver,ScalarABI,ReceiptStart}; do
    lean "${flags[@]}" -o "$scratch/imports/$module.olean" "$module.lean"
  done
  lean --run Main.lean compile contracts/WitnessSource.lean \
    --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
    --emit ledger --emit witness --emit control --bindings typescript --output "$scratch/artifacts"
  lean "${flags[@]}" --run scripts/proofs/SDKApprovalIdentity.lean
  lean "${flags[@]}" --run scripts/proofs/SDKScalarStatement.lean "$scratch/artifacts"
  lean "${flags[@]}" --run scripts/proofs/SDKDeploymentReceipt.lean
  lean "${flags[@]}" --run scripts/proofs/SDKCompetingAttempts.lean
  lean "${flags[@]}" --run scripts/proofs/SDKScalarABI.lean "$scratch/artifacts"
  lean "${flags[@]}" --run scripts/proofs/SDKReceiptStart.lean
  lean "${flags[@]}" -o "$scratch/imports/SDKBoundaryEvidence.olean" \
    scripts/proofs/SDKBoundaryEvidence.lean > "$scratch/report.json"
  mkdir "$scratch/retry"
  lean "${flags[@]}" -o "$scratch/imports/SDKRetryEvidence.olean" \
    scripts/proofs/SDKRetryEvidence.lean > "$scratch/retry/report.json"
  lean "${flags[@]}" --run scripts/proofs/SDKSubmissionRace.lean
  mkdir "$scratch/submission"
  lean "${flags[@]}" -o "$scratch/imports/SDKSubmissionEvidence.olean" \
    scripts/proofs/SDKSubmissionEvidence.lean > "$scratch/submission/report.json"
  python3 -B scripts/proofs/check-sdk-boundaries.py "$scratch" "$exporter"
} >&2
cat "$scratch/report.json"
