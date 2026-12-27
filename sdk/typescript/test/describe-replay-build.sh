#!/usr/bin/env bash
# Rebuild the current checkout. Never start a ledger or accept a prebuilt SDK archive here.
set -euo pipefail
cd "$(dirname "$0")/../../.."
if [[ $# -ne 0 ]]; then
  echo "usage: bash sdk/typescript/test/describe-replay-build.sh > BUILD.json" >&2
  exit 2
fi
source scripts/noctium-dev-env.sh
: "${NOCTIUM_REPLAY_FIXTURE:?Set the absolute ScalarWitness fixture directory}"
mkdir -p build/experiments
work="$(mktemp -d "$PWD/build/experiments/sdk-build.XXXXXXXX")"
trap 'rm -rf "$work"' EXIT
lake build noctium >&2
cp docs/development/sdk-boundaries.json "$work/"
bash sdk/typescript/test/prepare-replay-build.sh "$work" >&2
python3 -B sdk/typescript/test/replay_build.py "$work"
