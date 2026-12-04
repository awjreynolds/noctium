#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$repo_root"
receipt=docs/development/utf8-byte-literals-receipt.json

: "${MAIN_CHECKOUT:?set MAIN_CHECKOUT to the canonical checkout path}"
MAIN_CHECKOUT=$(cd -- "$MAIN_CHECKOUT" && pwd)
COMPACTC_0361=${COMPACTC_0361:-$MAIN_CHECKOUT/build/experiments/1647-immediate-merge/compact-bin/compactc}
COMPACT_RUNTIME_0210=${COMPACT_RUNTIME_0210:-$MAIN_CHECKOUT/build/experiments/1647-immediate-merge/compact-runtime/package}
export CARGO_HOME=${CARGO_HOME:-$MAIN_CHECKOUT/build/toolchains/cargo}
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$MAIN_CHECKOUT/runtime/target}
export PATH="$MAIN_CHECKOUT/build/toolchains/rustup/toolchains/1.100.0-aarch64-apple-darwin/bin:$PATH"
export LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-$MAIN_CHECKOUT/.lake/artifact-cache}
export LAKE_ARTIFACT_CACHE=true
export LAKE_RESTORE_ARTIFACTS=true

invalid_literal_source=${NOCTIUM_UTF8_INVALID_LITERAL_SOURCE:-tests/Utf8ByteLiteralTooNarrow.lean}
invalid_destination_source=${NOCTIUM_UTF8_INVALID_DESTINATION_SOURCE:-tests/Utf8ByteDestinationTooNarrow.lean}

check_source_pin() {
  local key=$1 path=$2 digest
  digest=$(jq -er --arg key "$key" '.sourceSha256[$key]' "$receipt")
  printf '%s  %s\n' "$digest" "$path" | shasum -a 256 -c
}

check_artifact_pin() {
  local key=$1 path=$2 digest
  digest=$(jq -er --arg key "$key" '.artifactSha256[$key]' "$receipt")
  printf '%s  %s\n' "$digest" "$path" | shasum -a 256 -c
}

check_source_pin lean tests/Utf8ByteLiterals.lean
check_source_pin leanNarrowLiteral tests/Utf8ByteLiteralTooNarrow.lean
check_source_pin leanNarrowDestination tests/Utf8ByteDestinationTooNarrow.lean
check_source_pin compact tests/compact/Utf8ByteLiterals.compact
check_source_pin compactNarrowLiteral tests/compact/Utf8ByteLiteralsInvalid.compact
check_source_pin compactNarrowDestination tests/compact/Utf8ByteLiteralsInvalidDestination.compact
check_source_pin profile profiles/midnight-ledger-9-zkir-3.2.1-target.json
check_source_pin compactRunner tests/compact/utf8-byte-literals.mjs
check_source_pin compactOracle tests/utf8-byte-literals-evidence.json
check_source_pin nativeTest runtime/tests/utf8_byte_literals.rs

"$COMPACTC_0361" --version | grep -F '0.36.1 (7fa3a117c '
jq -e '.name == "@midnight-ntwrk/compact-runtime" and .version == "0.21.0"' "$COMPACT_RUNTIME_0210/package.json" >/dev/null
lake env lean --version | grep -F 'Lean (version 4.35.0,'
rustc --version | grep -F 'rustc 1.100.0 '
cargo --version | grep -F 'cargo 1.100.0 '

mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/2180-utf8-byte-literals.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
lake env lean tests/Utf8ByteLiterals.lean
lake env lean tests/NativeBytes.lean

node tests/compact/utf8-byte-literals.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" > "$scratch/compact.json"
cmp tests/utf8-byte-literals-evidence.json "$scratch/compact.json"

lake env lean --run NoctiumMain.lean compile tests/Utf8ByteLiterals.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$scratch/native"

expect_rejection() {
  local source=$1 output=$2 log=$3 diagnostic=$4
  if lake env lean --run NoctiumMain.lean compile "$source" \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$output" > "$log" 2>&1; then
    echo "expected rejection for $source, but it compiled" >&2
    return 1
  fi
  if ! grep -F "$diagnostic" "$log" >/dev/null; then
    echo "expected diagnostic for $source: $diagnostic" >&2
    cat "$log" >&2
    return 1
  fi
  if [ -e "$output" ]; then
    echo "rejected source created output: $output" >&2
    return 1
  fi
  cat "$log"
}

expect_rejection "$invalid_literal_source" "$scratch/reject-literal" \
  "$scratch/reject-literal.log" \
  'tests/Utf8ByteLiteralTooNarrow.lean:7:47: error: byte string literal exceeds its declared length 1'
expect_rejection "$invalid_destination_source" "$scratch/reject-destination" \
  "$scratch/reject-destination.log" \
  'tests/Utf8ByteDestinationTooNarrow.lean:7:29: error: Noctium expression type mismatch'

check_artifact_pin metadata "$scratch/native/noctium.json"
check_artifact_pin plan "$scratch/native/Utf8ByteLiterals.inspect.impact.json"
check_artifact_pin circuit "$scratch/native/Utf8ByteLiterals.inspect.zkir"

NOCTIUM_UTF8_BYTE_LITERAL_DIR="$scratch/native" cargo test --locked --offline \
  --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
  --test utf8_byte_literals utf8_literals_match_compact_and_bind_padded_byte \
  -- --ignored --exact

python3 -B scripts/check-compact-capability-register.py
