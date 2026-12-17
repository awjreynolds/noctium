#!/usr/bin/env bash
# Use the exact directory validated by check-sdk-inventory.sh.
set -euo pipefail
scratch=${1:?absolute scratch directory}
witness=${2:?absolute WitnessSource output directory}
lake build Noctium.Verification.NativeRelationJson Noctium.Verification.ImpactScheduleComparison
export LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
mkdir -p "$scratch/imports/proofs"
for module in SDKScalarRelation SDKScalarImpact; do
  lean -D Elab.async=false -D warningAsError=true \
    -o "$scratch/imports/proofs/$module.olean" "proofs/$module.lean"
done
lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarNative.lean "$witness"
