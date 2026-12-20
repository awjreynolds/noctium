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
bash sdk/typescript/test/prepare-localnet.sh "$work" "$@"
python3 -B sdk/typescript/test/check-live-qualification.py "$work"
python3 -B sdk/typescript/test/localnet.py "$work"
