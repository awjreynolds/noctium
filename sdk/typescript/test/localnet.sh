#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
source scripts/noctium-dev-env.sh
: "${NOCTIUM_REPLAY_FIXTURE:?Set the absolute K7 fixture directory}"
: "${NOCTIUM_REPLAY_PARAMETERS:?Set the absolute Ledger 9 funding parameter directory}"
: "${CHROME:?Set the path to Chrome}"
mkdir -p build/experiments
work="$(mktemp -d "$PWD/build/experiments/sdk-localnet.XXXXXX")"
trap 'rm -rf "$work"' EXIT
fixture="$NOCTIUM_REPLAY_FIXTURE"
export NOCTIUM_SDK_BOUNDARY_REPORT="$work/sdk-boundaries.json"
bash scripts/proofs/replay-sdk-boundaries.sh > "$NOCTIUM_SDK_BOUNDARY_REPORT"
NOCTIUM_PAIR_WITNESS_PROOF_SRS="$fixture/web/srs" bash scripts/proofs/replay-sdk-scalar.sh "$work/scalar-profile"
bash sdk/typescript/test/prepare-replay-build.sh "$work" "$@"
python3 -B sdk/typescript/test/localnet.py "$work"
