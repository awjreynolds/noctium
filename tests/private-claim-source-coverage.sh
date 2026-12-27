#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"

mkdir -p build/experiments
imports=$(mktemp -d "$PWD/build/experiments/private-claim-coverage.XXXXXX")
trap 'rm -rf -- "$imports"' EXIT
mkdir "$imports/examples" "$imports/proofs"
# Modules left in the shared Lake directory would hide later replays' own modules.
# Resolve its path once, so that these modules come first here too.
base_lean_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$imports:$base_lean_path"
lean -D Elab.async=false -o "$imports/examples/PrivateClaim.olean" examples/PrivateClaim.lean
lean -D Elab.async=false -o "$imports/proofs/PrivateClaim.olean" proofs/PrivateClaim.lean
lean -D Elab.async=false -o "$imports/proofs/PrivateClaimVerification.olean" proofs/PrivateClaimVerification.lean
lean tests/PrivateClaimSourceCoverage.lean
echo "PrivateClaim source proof coverage checked"
