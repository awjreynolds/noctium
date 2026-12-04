#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
receipt=${1:-$repo_root/docs/development/nested-fixed-byte-record-map-lookup-abi-receipt.json}
[[ -f $receipt ]] || { printf 'Receipt missing: %s\n' "$receipt" >&2; exit 2; }
receipt=$(cd -- "$(dirname -- "$receipt")" && pwd)/$(basename -- "$receipt")
shared_root=$(git -C "$repo_root" rev-parse --path-format=absolute --git-common-dir)
shared_root=$(cd -- "$shared_root/.." && pwd)
revision=247b5898c0b142570f45d0eabf7563da1f9563af

: "${COMPACTC_0361:?Set COMPACTC_0361 to the pinned Compact compiler}"
: "${COMPACT_RUNTIME_0210:?Set COMPACT_RUNTIME_0210 to the pinned Compact Runtime package}"
[[ $COMPACTC_0361 == /* && $COMPACT_RUNTIME_0210 == /* ]] || {
  printf 'Compact tool paths must be absolute.\n' >&2
  exit 2
}
[[ $("$COMPACTC_0361" --version) == '0.36.1 (7fa3a117c 2026-11-11)' ]]
[[ $(node -p 'require(process.argv[1]).version' "$COMPACT_RUNTIME_0210/package.json") == 0.21.0 ]]
if ! command -v cargo >/dev/null 2>&1; then
  export CARGO_HOME=${CARGO_HOME:-$shared_root/build/toolchains/cargo}
  export RUSTUP_HOME=${RUSTUP_HOME:-$shared_root/build/toolchains/rustup}
  export PATH="$CARGO_HOME/bin:$PATH"
fi
[[ $(cargo +1.100.0 --version) == 'cargo 1.100.0'* ]]
[[ $(rustc +1.100.0 --version) == 'rustc 1.100.0'* ]]
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$shared_root/runtime/target}
git -C "$repo_root" cat-file -e "$revision^{commit}"

verify_pins() {
  python3 - "$receipt" "$1" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
source = Path(sys.argv[2])
if receipt['replay'] != {
    'sourceRevision': '247b5898c0b142570f45d0eabf7563da1f9563af',
    'launcher': 'tests/compact/replay-nested-fixed-byte-record-map-lookup-abi.sh',
}:
    raise SystemExit('replay revision or launcher differs from the pinned source')
pins = {
    'rustLookupTest': 'runtime/tests/nested_fixed_byte_record_map_lookup_abi.rs',
    'compactRunner': 'tests/compact/swift-nested-fixed-byte-record-map.mjs',
    'compactOracle': 'sdk/swift/Tests/NoctiumTests/Fixtures/NestedFixedByteRecordMap/compact.json',
    'compactMembershipControl': 'runtime/tests/fixtures/nested-fixed-byte-record-map/compact-0.36.1.json',
    'plan': 'sdk/swift/Tests/NoctiumTests/Fixtures/NestedFixedByteRecordMap/plan.impact.json',
    'populatedSnapshot': 'sdk/swift/Tests/NoctiumTests/Fixtures/NestedFixedByteRecordMap/populated.state',
    'emptySnapshot': 'sdk/swift/Tests/NoctiumTests/Fixtures/NestedFixedByteRecordMap/empty.state',
}
if set(receipt['sha256']) != set(pins):
    raise SystemExit('receipt pin inventory differs from the recorded inputs')
for name, relative in pins.items():
    path = source / relative
    try:
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    expected = receipt['sha256'][name]
    if actual != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {actual}')
PY
}

mkdir -p "$shared_root/build/experiments"
session=$(mktemp -d "$shared_root/build/experiments/2251-record-map-session.XXXXXXXX")
trap 'rm -rf -- "$session"' EXIT

for pass in first second; do
  scratch=$(mktemp -d "$session/$pass.XXXXXXXX")
  source="$scratch/source"
  mkdir "$source"
  git -C "$repo_root" archive "$revision" | tar -x -C "$source"
  printf 'Replay pass: %s\n' "$pass"
  verify_pins "$source"
  cd "$source"
  node tests/compact/swift-nested-fixed-byte-record-map.mjs \
    "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" > "$scratch/compact.json"
  python3 - "$source/sdk/swift/Tests/NoctiumTests/Fixtures/NestedFixedByteRecordMap/compact.json" \
    "$scratch/compact.json" <<'PY'
import json
from pathlib import Path
import sys
expected, actual = (json.loads(Path(path).read_text()) for path in sys.argv[1:])
if json.dumps(actual, sort_keys=True) != json.dumps(expected, sort_keys=True):
    raise SystemExit('Compact output differs from the type-sensitive retained oracle')
PY

  tampered="$scratch/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['sha256']['populatedSnapshot'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  original_receipt=$receipt
  receipt=$tampered
  if verify_pins "$source" > "$scratch/tampered.stdout" 2> "$scratch/tampered.stderr"; then
    printf 'Changed populated-state digest passed verification.\n' >&2
    exit 1
  fi
  receipt=$original_receipt
  grep -Fq 'pin mismatch: populated.state:' "$scratch/tampered.stderr"
  printf 'Changed populated-state digest rejected before native test.\n'
  verify_pins "$source"

  # Cargo otherwise reuses a test binary with the previous archive's compiled fixture path.
  touch "$source/runtime/tests/nested_fixed_byte_record_map_lookup_abi.rs"
  cargo +1.100.0 test --locked --offline --manifest-path "$source/runtime/Cargo.toml" \
    --no-default-features --features zkir-321 --test nested_fixed_byte_record_map_lookup_abi \
    selected_fixed_byte_record_map_lookup_matches_compact -- --exact --nocapture
  cd "$repo_root"
  rm -rf -- "$scratch"
done
printf 'Two clean record-key Map C lookup replay passes completed.\n'
