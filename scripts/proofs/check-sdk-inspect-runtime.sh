#!/usr/bin/env bash
# Exercise the same generated constructor and inspection binding against native execution.
set -euo pipefail
scratch=${1:?absolute scalar replay directory}
[[ "$scratch" == /* ]] || exit 2
work="$scratch/inspect-abi"
export NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR="$scratch/ctor"
export NOCTIUM_CONSTRUCTOR_SDK_FRAMES="$work/constructor.ndjson"
export NOCTIUM_INSPECTION_SDK_FRAMES="$work/sdk.jsonl"
bash scripts/proofs/build-sdk-inspect-client.sh "$scratch/ctor" "$work/client"
binding="$work/client/dist/ConstructorPreflight.inspect.js"
node sdk/typescript/test/generated/constructor-frames.mjs "$binding" > "$NOCTIUM_CONSTRUCTOR_SDK_FRAMES"
cmp "$scratch/initializer-abi/lean.jsonl" "$NOCTIUM_CONSTRUCTOR_SDK_FRAMES"
node scripts/proofs/sdk-inspect-abi.mjs "$binding" > "$NOCTIUM_INSPECTION_SDK_FRAMES"
python3 -B scripts/proofs/check-sdk-inspect-frames.py "$work/lean.jsonl" "$NOCTIUM_INSPECTION_SDK_FRAMES"
name=generated_inspection_checks_all_frames
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test constructor_preflight \
  -- --ignored --exact --color never --format pretty "$name" | tee "$work/runtime.log"
grep -Fxq "test $name ... ok" "$work/runtime.log"
