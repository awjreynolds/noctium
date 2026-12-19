#!/usr/bin/env bash
# Reuse the inventory, checked plan and Lean oracle from this scalar replay.
set -euo pipefail
scratch=${1:?absolute scalar replay directory}
srs=${2:?K7 proof parameters}
[[ "$scratch" == /* && -f "$srs" ]] || exit 2
if [[ "$srs" != /* ]]; then srs="$PWD/$srs"; fi
ctor="$scratch/ctor"
work="$scratch/initializer-deployment"
mkdir "$work"
sdk="$PWD/sdk/typescript"
client="$work/client"
package="$client/node_modules/@noctium/sdk"
mkdir -p "$package" "$client/src"
cp "$sdk/package.json" "$package/"
printf '{"type":"module"}\n' > "$client/package.json"
tsc="$sdk/node_modules/.bin/tsc"
"$tsc" -p "$sdk/tsconfig.json" --outDir "$package/dist"
cp "$ctor/bindings/typescript/ConstructorPreflight.inspect.ts" "$client/src/"
"$tsc" --strict --target ES2022 --module NodeNext --lib ES2022 --exactOptionalPropertyTypes \
  --noUncheckedIndexedAccess --outDir "$client/dist" "$client/src/ConstructorPreflight.inspect.ts"
node "$sdk/test/generated/constructor-frames.mjs" "$client/dist/ConstructorPreflight.inspect.js" > "$work/constructor.ndjson"
cmp "$scratch/initializer-abi/lean.jsonl" "$work/constructor.ndjson"
export NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR="$ctor"
export NOCTIUM_CONSTRUCTOR_PROOF_SRS="$srs"
export NOCTIUM_CONSTRUCTOR_SDK_FRAMES="$work/constructor.ndjson"
export NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS="$work/deploy-actions"
test_name=assembly::tests::constructor_deployment_bytes_match_both_targets
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --lib \
  -- --ignored --exact --color never --format pretty "$test_name" | tee "$work/replay.log"
grep -Fxq "test $test_name ... ok" "$work/replay.log"
inputs=("$scratch/sdk-registry.json" "$ctor" "$NOCTIUM_CONSTRUCTOR_SDK_FRAMES" "$NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS")
python3 -B tests/check-sdk-initializer-deployment.py "${inputs[@]}"
python3 -B scripts/proofs/check-sdk-initializer-deployment.py "${inputs[@]}" \
  --verify docs/development/sdk-initializer-deployment.json --output "$work/report.json"
