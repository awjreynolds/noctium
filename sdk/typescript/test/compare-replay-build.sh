#!/usr/bin/env bash
# Rebuild the current checkout. Never start a ledger or accept a prebuilt SDK archive here.
set -euo pipefail
cd "$(dirname "$0")/../../.."
[[ $# -eq 0 ]] || { echo "usage: bash sdk/typescript/test/compare-replay-build.sh" >&2; exit 2; }
source scripts/noctium-dev-env.sh
: "${NOCTIUM_REPLAY_FIXTURE:?Set the absolute K7 fixture directory}"
: "${CHROME:?Set the path to Chrome for its version check}"
mkdir -p build/experiments
work="$(mktemp -d "$PWD/build/experiments/sdk-build-compare.XXXXXXXX")"
trap 'rm -rf "$work"' EXIT
lake build noctium >&2
cp docs/development/sdk-boundaries.json "$work/"
bash sdk/typescript/test/prepare-replay-build.sh "$work" >&2
python3 -B sdk/typescript/test/replay_build.py "$work"
