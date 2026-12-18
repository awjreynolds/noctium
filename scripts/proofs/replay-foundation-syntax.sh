#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/foundation-syntax.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
unset LEAN_PATH
lake build Noctium.Frontend Noctium.Claim Noctium.Verification \
  Noctium.Verification.ScalarNormalization Noctium.Verification.SourceEffects
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
mkdir -p "$scratch"/{scripts/proofs,examples,proofs}
lean -DwarningAsError=true -o "$scratch/scripts/proofs/FoundationSourceSyntax.olean" \
  scripts/proofs/FoundationSourceSyntax.lean
lean -DwarningAsError=true scripts/proofs/CheckFoundationSourceSyntax.lean
for module in examples/PrivateClaim proofs/PrivateClaim proofs/PrivateClaimVerification \
              proofs/PrivateClaimElaboration examples/BoundedScalars \
              proofs/BoundedScalarsVerification proofs/BoundedScalarsElaboration; do
  lean -DElab.async=false -o "$scratch/$module.olean" "$module.lean"
done
lean -DElab.async=false -DwarningAsError=true proofs/FoundationSourceBridge.lean
