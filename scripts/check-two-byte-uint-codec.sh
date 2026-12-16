#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/noctium-dev-env.sh

mkdir -p build/experiments
scratch=$(mktemp -d build/experiments/two-byte-uint.XXXXXX)
trap 'rm -rf -- "$scratch"' EXIT
compiler=(.lake/build/bin/noctium compile)
target=(--target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger)
if "${compiler[@]}" tests/TwoByteUintCodecInvalid.lean "${target[@]}" --output "$scratch/invalid" >"$scratch/rejected.log" 2>&1; then
  echo "One-byte destination accepted a two-byte Uint" >&2
  exit 1
fi
grep -F 'serialize requires a byte length from 2 through 1024' "$scratch/rejected.log"
test ! -e "$scratch/invalid"
"${compiler[@]}" tests/TwoByteUintCodec.lean "${target[@]}" --output "$scratch/native"
case_name=two_byte_uint_codec_matches_compact_and_checks_bounds
NOCTIUM_TWO_BYTE_UINT_CODEC_DIR="$PWD/$scratch/native" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
    --no-default-features --features zkir-321 --test two_byte_uint_codec \
    -- "$case_name" --ignored --exact | tee "$scratch/result.log"
# Cargo exits successfully when a renamed test leaves an empty selection.
grep -Fx "test $case_name ... ok" "$scratch/result.log"
