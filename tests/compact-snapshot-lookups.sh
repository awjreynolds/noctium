#!/usr/bin/env bash
# Compare C snapshot lookups of record keys with fresh Compact output.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${COMPACTC:?}" "${COMPACT_RUNTIME:?}"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/lookups.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

rust_test() {
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
    --test "$1" "$2" -- --exact | tee "$scratch/rust.log"
  grep -Fq '1 passed; 0 failed' "$scratch/rust.log"
}

node tests/compact/swift-nested-fixed-byte-record-map.mjs "$COMPACTC" \
  "$COMPACT_RUNTIME" >"$scratch/records.json"
diff <(jq -S . "$scratch/records.json") \
  <(jq -S . sdk/swift/Tests/NoctiumTests/Fixtures/NestedFixedByteRecordMap/compact.json)
rust_test nested_fixed_byte_record_map_lookup_abi \
  selected_fixed_byte_record_map_lookup_matches_compact
