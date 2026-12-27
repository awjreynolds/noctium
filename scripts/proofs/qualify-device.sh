#!/usr/bin/env bash
set -euo pipefail

# Qualify the one phone connected by USB: qualify-device.sh ios|android
repo="$(cd "$(dirname "$0")/../.." && pwd)"
source "$repo/scripts/noctium-dev-env.sh"
cache=$NOCTIUM_CHECKOUT/build
export NOCTIUM_REPLAY_PARAMETERS=${NOCTIUM_REPLAY_PARAMETERS:-$cache/verified-params}
export NOCTIUM_TYPED_WITNESS_BUNDLE=${NOCTIUM_TYPED_WITNESS_BUNDLE:-$cache/experiments/scalar-witness/fixture/bundle}
exec python3 -B "$repo/scripts/proofs/qualify-device.py" "$@"
