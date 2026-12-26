#!/usr/bin/env bash
# Read a Counter and List and Map pages through the packaged Swift library, from current compiler output.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${COMPACTC:?}" "${COMPACT_RUNTIME:?}"
: "${NOCTIUM_DEEP_OPAQUE_BYTES_LIST_DIR:?}" "${NOCTIUM_DEEP_OPAQUE_BYTES_LIST_COMPACT:?}"
: "${NOCTIUM_COUNTER_SNAPSHOT_SOURCE_DIR:?}"
fixtures=sdk/swift/Tests/NoctiumTests/Fixtures
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/swift-pages.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

rust_test() {
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
    --test "$1" "$2" -- --include-ignored --exact | tee "$scratch/rust.log"
  grep -Fq '1 passed; 0 failed' "$scratch/rust.log"
}

node tests/compact/swift-nested-field-bool-map.mjs "$COMPACTC" "$COMPACT_RUNTIME" \
  >"$scratch/nested-bool.json"
cmp "$scratch/nested-bool.json" "$fixtures/NestedFieldBoolMap/compact.json"
rust_test collection_reads swift_nested_field_bool_map_fixture_matches_compact_and_native_abi
rust_test counter_snapshot_ffi source_emitted_counter_snapshots_match_compact_getters
rust_test deep_opaque_bytes_list \
  deep_opaque_bytes_list_matches_compact_and_preserves_the_sibling_group
cmp "$NOCTIUM_DEEP_OPAQUE_BYTES_LIST_COMPACT" "$fixtures/DeepOpaqueBytesList/compact.json"

bash sdk/swift/package.sh "$scratch/package" aarch64-apple-darwin
CLANG_MODULE_CACHE_PATH="$scratch/clang" SWIFTPM_MODULECACHE_OVERRIDE="$scratch/modules" \
  XDG_CACHE_HOME="$scratch/xdg" swift test --disable-sandbox --package-path "$scratch/package" \
  --scratch-path "$scratch/build" --cache-path "$scratch/cache" --manifest-cache local \
  --filter 'CounterSnapshotTests|DeepOpaqueBytesListPageTests|NestedFieldBoolMapPageTests' 2>&1 |
  tee "$scratch/swift.log"
grep -Eq 'Executed 3 tests, with 0 failures' "$scratch/swift.log"
# Keep the program that ran, and name it as Cargo names a test program.
bundle=$(find "$scratch/build" -type d -name '*.xctest' -print -quit)
program=${CARGO_TARGET_DIR:-runtime/target}/swift-snapshot-pages
cp "$bundle/Contents/MacOS/$(basename "$bundle" .xctest)" "$program"
echo "     Running Swift snapshot page tests ($program)"
