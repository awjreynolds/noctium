#!/usr/bin/env bash
# Prepare the checked build for localnet.py. The caller owns the scratch directory.
set -euo pipefail
cd "$(dirname "$0")/../../.."
source scripts/noctium-dev-env.sh
work=${1:?Pass the absolute private work directory}
shift
[[ "$work" == /* && -d "$work" && $# -le 1 ]]
if [[ $# == 1 ]]; then [[ -f "$1" ]]; fi
fixture="${NOCTIUM_REPLAY_FIXTURE:?Set the absolute K7 fixture directory}"
export NOCTIUM_SDK_BOUNDARY_REPORT="$work/sdk-boundaries.json"
bash scripts/proofs/replay-sdk-boundaries.sh > "$NOCTIUM_SDK_BOUNDARY_REPORT"
NOCTIUM_PAIR_WITNESS_PROOF_SRS="$fixture/web/srs" bash scripts/proofs/replay-sdk-scalar.sh "$work/scalar-profile"
bash sdk/typescript/test/prepare-replay-build.sh "$work" "$@"
