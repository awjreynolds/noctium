#!/usr/bin/env bash
set -euo pipefail

cd "$(git rev-parse --show-toplevel)"
source scripts/noctium-dev-env.sh
receipt=docs/development/two-byte-uint-codec-receipt.json

: "${COMPACTC_0361:?Set the absolute path to the Compact compiler launcher}"
: "${COMPACT_RUNTIME_0210:?Set the absolute path to the installed Compact Runtime package}"
: "${COMPACT_RUNTIME_ARCHIVE_0210:?Set the absolute path to the official Compact Runtime archive}"
if [[ $COMPACTC_0361 != /* || $COMPACT_RUNTIME_0210 != /* || $COMPACT_RUNTIME_ARCHIVE_0210 != /* ]]; then
  echo 'Use absolute paths for Compact replay inputs.' >&2
  exit 1
fi

check_pin() {
  local expected
  expected=$(jq -er --arg group "$1" --arg key "$2" '.[$group][$key]' "$receipt")
  printf '%s  %s\n' "$expected" "$3" | shasum -a 256 -c
}

compact_dir=$(cd -P -- "${COMPACTC_0361%/*}/" && pwd -P)
compact_binary="$compact_dir/compactc.bin"
check_pin toolchains compactCompilerSha256 "$COMPACTC_0361"
check_pin toolchains compactCompilerBinarySha256 "$compact_binary"
check_pin toolchains compactRuntimeArchiveSha256 "$COMPACT_RUNTIME_ARCHIVE_0210"
check_pin toolchains compactRuntimePackageSha256 "$COMPACT_RUNTIME_0210/package.json"

check_pin sha256 leanSource tests/TwoByteUintCodec.lean
check_pin sha256 leanInvalidSource tests/TwoByteUintCodecInvalid.lean
check_pin sha256 compactSource tests/compact/TwoByteUintCodec.compact
check_pin sha256 compactRunner tests/compact/two-byte-uint-codec.mjs
check_pin sha256 compactOracle tests/two-byte-uint-codec-evidence.json
check_pin sha256 rustTest runtime/tests/two_byte_uint_codec.rs

mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/2314-two-byte-uint-codec.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
tar -xzf "$COMPACT_RUNTIME_ARCHIVE_0210" -C "$scratch"
diff -qr "$scratch/package" "$COMPACT_RUNTIME_0210"

# Preserve the launcher environment while calling the verified binary directly.
test "$(PATH="$compact_dir:$PATH" "$compact_binary" --version)" = "$(jq -er .toolchains.compactCompiler "$receipt")"
jq -e --arg version "$(jq -er .toolchains.compactRuntime "$receipt")" \
  '.name == "@midnight-ntwrk/compact-runtime" and .version == $version' \
  "$COMPACT_RUNTIME_0210/package.json" >/dev/null
lake env lean --version | grep -F 'Lean (version 4.35.0,'
rustc +1.100.0 --version | grep -F 'rustc 1.100.0 '

node_executable=$(command -v node)
PATH="$compact_dir:$PATH" "$node_executable" tests/compact/two-byte-uint-codec.mjs "$compact_binary" "$COMPACT_RUNTIME_0210" > "$scratch/compact.json"
check_pin sha256 compactOracle "$scratch/compact.json"
cmp tests/two-byte-uint-codec-evidence.json "$scratch/compact.json"
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
lake env lean tests/TwoByteUintCodec.lean
if lake env lean --run NoctiumMain.lean compile tests/TwoByteUintCodecInvalid.lean --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger --output "$scratch/invalid" > "$scratch/invalid.log" 2>&1
then
  echo 'one-byte Noctium source accepted' >&2
  exit 1
fi
grep -F 'serialize requires a byte length from 2 through 1024' "$scratch/invalid.log"
test ! -e "$scratch/invalid"
lake env lean --run NoctiumMain.lean compile tests/TwoByteUintCodec.lean --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger --output "$scratch/native"

check_pin sha256 encodePlan "$scratch/native/TwoByteUintCodec.encode.impact.json"
check_pin sha256 encodeZkir "$scratch/native/TwoByteUintCodec.encode.zkir"
check_pin sha256 decodePlan "$scratch/native/TwoByteUintCodec.decode.impact.json"
check_pin sha256 decodeZkir "$scratch/native/TwoByteUintCodec.decode.zkir"

NOCTIUM_TWO_BYTE_UINT_CODEC_DIR="$scratch/native" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test two_byte_uint_codec two_byte_uint_codec_matches_compact_and_checks_bounds -- --ignored --exact
python3 -B scripts/check-compact-capability-register.py
python3 -B tests/test_compact_capability_register.py
