#!/usr/bin/env bash
# Run against the pinned public ScalarWitness artifacts and isolated development genesis.
set -euo pipefail
cd "$(dirname "$0")/../../.."
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
work="$(mktemp -d "$PWD/build/experiments/qualify-ts.XXXXXX")"
trap 'rm -rf "$work"' EXIT
bash sdk/typescript/test/check-qualification-package.sh "$work/package"
sdk/typescript/test/localnet.sh "$work/package/"*.tgz
