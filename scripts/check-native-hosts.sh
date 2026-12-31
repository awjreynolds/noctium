#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || ( $# == 1 && $1 != --portable ) ]]; then
  echo 'usage: bash scripts/check-native-hosts.sh [--portable]' >&2
  exit 2
fi
if [[ $# == 0 && ( $(uname -s) != Darwin || $(uname -m) != arm64 ) ]]; then
  echo 'The full host check needs Apple silicon and Xcode. Use --portable for the Rust checks.' >&2
  exit 2
fi
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/native-hosts.XXXXXX")
trap 'rm -rf -- "$work"' EXIT

python3 -B scripts/compact_tools.py >"$work/tools"
{
  read -r COMPACTC
  read -r COMPACT_RUNTIME
} <"$work/tools"
export COMPACTC COMPACT_RUNTIME
cli=.lake/build/bin/noctium
export NOCTIUM_EVENT_ROLLBACK_ARTIFACTS="$work/events"
"$cli" compile contracts/EventAssertionRollback.lean --output "$NOCTIUM_EVENT_ROLLBACK_ARTIFACTS"
bash tests/event-assertion-rollback.sh
bash tests/compact-snapshot-lookups.sh

if [[ ${1:-} == --portable ]]; then
  exit 0
fi
bash tests/public-address-control-smoke.sh
bash tests/collection-cpp.sh "$work/collection"
export NOCTIUM_COLLECTION_CPP="$work/collection/host"
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --test merkle_reads \
  the_cpp_client_gives_the_same_merkle_reads_as_the_c_abi -- --ignored --exact | tee "$work/reads"
grep -Fq '1 passed; 0 failed' "$work/reads"
bash tests/composition-cpp.sh "$work/composition"
test -x "$work/composition/host"

export NOCTIUM_COUNTER_SNAPSHOT_SOURCE_DIR="$work/counter"
export NOCTIUM_DEEP_OPAQUE_BYTES_LIST_DIR="$work/list"
export NOCTIUM_DEEP_OPAQUE_BYTES_LIST_COMPACT="$work/list.json"
node tests/compact/deep-opaque-bytes-list.mjs "$COMPACTC" "$COMPACT_RUNTIME" >"$NOCTIUM_DEEP_OPAQUE_BYTES_LIST_COMPACT"
"$cli" compile tests/NativeCounter.lean --emit ledger --output "$NOCTIUM_COUNTER_SNAPSHOT_SOURCE_DIR"
"$cli" compile tests/DeepOpaqueBytesList.lean --emit ledger --emit witness --output "$NOCTIUM_DEEP_OPAQUE_BYTES_LIST_DIR"
for fixture in CounterSnapshot DeepOpaqueBytesList NestedFieldBoolMap; do
  cmp "runtime/tests/fixtures/snapshots/$fixture/plan.impact.json" \
    "sdk/swift/Tests/NoctiumTests/Fixtures/$fixture/plan.impact.json"
done
bash tests/swift-snapshot-pages.sh
