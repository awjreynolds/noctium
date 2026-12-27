#!/usr/bin/env bash
# Write what the Lean model observes for a sequence of BoundedScalars calls to OUTPUT/history.json.
set -euo pipefail
cd "$(dirname "$0")/../.."

output=${1:?pass a new output directory}
lake build Noctium.Compiler Noctium.Frontend Noctium.Verification \
  Noctium.Verification.ScalarNormalization Noctium.Verification.SourceEffects \
  Noctium.Verification.BoundedScalarsImpact Noctium.Verification.BoundedScalarsRelation \
  Noctium.Verification.ArtifactCertificate Noctium.Verification.ImpactDecimal \
  Noctium.Verification.ImpactScheduleComparison
mkdir -p "$output/modules/examples" "$output/modules/proofs"
output=$(cd "$output" && pwd)
LEAN_PATH="$output/modules:$(lake env printenv LEAN_PATH)"
export LEAN_PATH

lean -o "$output/modules/examples/BoundedScalars.olean" examples/BoundedScalars.lean
for name in Verification SourceHistory Identity Operation Reconstruction ABI ObservedSoundness \
  ObservedHistory; do
  lean -D Elab.async=false -o "$output/modules/proofs/BoundedScalars$name.olean" \
    "proofs/BoundedScalars$name.lean"
done
lean --run NoctiumMain.lean compile examples/BoundedScalars.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json --emit ledger \
  --output "$output/artifacts"
lean --run scripts/proofs/BoundedScalarsHistoryReplay.lean "$output/artifacts" \
  "$output/history.json"
