#!/usr/bin/env bash
# Reuse the inventory, checked plan and Lean oracle from this scalar replay.
set -euo pipefail
[[ $# == 2 || ( $# == 3 && ( $3 == --exhaustive || $3 == --produce ) ) ]] || exit 2
scratch=${1:?absolute scalar replay directory}
srs=${2:?K9 proof parameters}
[[ "$scratch" == /* && -f "$srs" ]] || exit 2
if [[ "$srs" != /* ]]; then srs="$PWD/$srs"; fi
ctor="$scratch/ctor"
work="$scratch/initializer-deployment"
mkdir "$work"
export NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR="$ctor"
export NOCTIUM_CONSTRUCTOR_PROOF_SRS="$srs"
export NOCTIUM_CONSTRUCTOR_SDK_FRAMES="$scratch/inspect-abi/constructor.ndjson"
export NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS="$work/deploy-actions"
unset NOCTIUM_CONSTRUCTOR_DEPLOY_CORPUS
if [[ $# == 3 ]]; then
  export NOCTIUM_CONSTRUCTOR_DEPLOY_CORPUS="$work/corpus.bin"
fi
test_name=assembly::tests::constructor_deployment_bytes_match_the_sdk_frames
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --lib \
  -- --ignored --exact --color never --format pretty "$test_name" | tee "$work/replay.log"
grep -Fxq "test $test_name ... ok" "$work/replay.log"
inputs=("$scratch/sdk-registry.json" "$ctor" "$NOCTIUM_CONSTRUCTOR_SDK_FRAMES" "$NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS")
if [[ ${3:-} == --produce ]]; then
  python3 -B tests/check-sdk-initializer-deployment.py "${inputs[@]}"
  python3 -B scripts/proofs/produce-sdk-deployment.py "${inputs[@]}" "$NOCTIUM_CONSTRUCTOR_DEPLOY_CORPUS" "$work"
  exit 0
fi
status=0
python3 -B tests/check-sdk-initializer-deployment.py "${inputs[@]}" || status=$?
python3 -B scripts/proofs/check-sdk-initializer-deployment.py "${inputs[@]}" \
  --verify docs/development/sdk-initializer-deployment.json --output "$work/report.json" || status=$?
if [[ -n "${NOCTIUM_CONSTRUCTOR_DEPLOY_CORPUS:-}" ]]; then
  inputs=("$NOCTIUM_CONSTRUCTOR_DEPLOY_CORPUS" "$NOCTIUM_CONSTRUCTOR_SDK_FRAMES" "$NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS")
  python3 -B scripts/proofs/check-sdk-deployment-corpus.py "${inputs[@]}" \
    --sample-report "$work/report.json" \
    --verify docs/development/sdk-deployment-corpus.json --output "$work/corpus.json" || status=$?
  python3 -B tests/check-sdk-deployment-corpus.py "${inputs[@]}" || status=$?
fi
exit "$status"
