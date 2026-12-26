#!/usr/bin/env bash
# Prepare the checked build for localnet.py. The caller owns the scratch directory.
set -euo pipefail
cd "$(dirname "$0")/../../.."
source scripts/noctium-dev-env.sh
work=${1:?Pass the absolute private work directory}
shift
[[ "$work" == /* && -d "$work" && $# -le 1 ]]
if [[ $# == 1 ]]; then [[ -f "$1" ]]; fi
policy=${NOCTIUM_SDK_POLICY-sdk-development-v1}
case "$policy" in
  sdk-development-v1|sdk-strict-v1) ;;
  *) echo "Unknown SDK qualification policy" >&2; exit 2 ;;
esac
fixture="${NOCTIUM_REPLAY_FIXTURE:?Set the absolute ScalarWitness fixture directory}"
export NOCTIUM_SDK_BOUNDARY_REPORT="$work/sdk-boundaries.json"
bash scripts/proofs/replay-sdk-boundaries.sh > "$NOCTIUM_SDK_BOUNDARY_REPORT"
NOCTIUM_PAIR_WITNESS_PROOF_SRS="$fixture/web/srs" NOCTIUM_PAIR_CALLER_PROOF_SRS="$fixture/web/srs" \
  bash scripts/proofs/replay-sdk-scalar.sh "$work/scalar-profile"
python3 -B scripts/proofs/sdk-operation-coverage.py "$work/scalar-profile" \
  --policy "$policy" > "$work/sdk-coverage.json"
bash sdk/typescript/test/prepare-replay-build.sh "$work" "$@"
NOCTIUM_SCALAR_MATRIX="$work/scalar-profile/sdk-scalar-matrix.tsv" \
  node sdk/typescript/test/scalar-processor-matrix.mjs "$work"
# Record the selected policy only after proof review and build preparation succeed.
printf '%s\n' "$policy" > "$work/sdk-policy"
