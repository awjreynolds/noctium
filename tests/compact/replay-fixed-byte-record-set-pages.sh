#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
receipt=${1:-$repo_root/docs/development/fixed-byte-record-set-pages-receipt.json}
[[ -f $receipt ]] || { printf 'Receipt missing: %s\n' "$receipt" >&2; exit 2; }
receipt=$(cd -- "$(dirname -- "$receipt")" && pwd)/$(basename -- "$receipt")
shared_root=$(git -C "$repo_root" rev-parse --path-format=absolute --git-common-dir)
shared_root=$(cd -- "$shared_root/.." && pwd)
revision=124c5f3a0cde7b78ccd00927985ba01124bb1b30

: "${COMPACTC_0361:?Set COMPACTC_0361 to the pinned Compact compiler}"
: "${COMPACT_RUNTIME_0210:?Set COMPACT_RUNTIME_0210 to the pinned Compact Runtime package}"
[[ $COMPACTC_0361 == /* && $COMPACT_RUNTIME_0210 == /* ]] || {
  printf 'Compact tool paths must be absolute.\n' >&2
  exit 2
}
[[ $("$COMPACTC_0361" --version) == '0.36.1 (7fa3a117c 2026-11-11)' ]]
[[ $(node -p 'require(process.argv[1]).version' "$COMPACT_RUNTIME_0210/package.json") == 0.21.0 ]]
[[ $(lake env lean --version) == 'Lean (version 4.35.0,'* ]]
if ! command -v cargo >/dev/null 2>&1; then
  export CARGO_HOME=${CARGO_HOME:-$shared_root/build/toolchains/cargo}
  export RUSTUP_HOME=${RUSTUP_HOME:-$shared_root/build/toolchains/rustup}
  export PATH="$CARGO_HOME/bin:$PATH"
fi
[[ $(cargo +1.100.0 --version) == 'cargo 1.100.0'* ]]
[[ $(rustc +1.100.0 --version) == 'rustc 1.100.0'* ]]
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$shared_root/runtime/target}
export LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-$shared_root/.lake/artifact-cache}
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
git -C "$repo_root" cat-file -e "$revision^{commit}"

verify_pins() {
  python3 - "$receipt" "$1" "$2" "$3" "$COMPACT_RUNTIME_0210/dist/index.js" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
source, compact, native, runtime_index = map(Path, sys.argv[2:])
if receipt['verifiedReplay'] != {
    'sourceRevision': '124c5f3a0cde7b78ccd00927985ba01124bb1b30',
    'launcher': 'tests/compact/replay-fixed-byte-record-set-pages.sh',
}:
    raise SystemExit('replay revision or launcher differs from the original merge')
sources = {
    'leanSource': 'tests/FixedByteRecordSet.lean',
    'compactSource': 'tests/compact/FixedByteRecordSet.compact',
    'compactRunner': 'tests/compact/fixed-byte-record-set.mjs',
    'nativeTest': 'runtime/tests/collection_reads.rs',
}
artifacts = {
    'nativePlan': 'FixedByteRecordSet.update.impact.json',
    'nativeZkir': 'FixedByteRecordSet.update.zkir',
}
if set(receipt['sha256']) != set(sources) | set(artifacts) | {'compactOutput'}:
    raise SystemExit('receipt pin inventory differs from four sources and three outputs')

def check(path, expected):
    try:
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if actual != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {actual}')

check(runtime_index, receipt['toolchain']['compactRuntimeIndexJsSha256'])
for name, relative in sources.items():
    check(source / relative, receipt['sha256'][name])
if compact != Path('-'):
    check(compact, receipt['sha256']['compactOutput'])
    output = json.loads(compact.read_text())
    if (json.dumps(output['outputs']) != json.dumps(receipt['expected']['compactOutputs'])
            or output['fixture'] != 'FixedByteRecordSet'
            or output['compact'] != '0.36.1 (7fa3a117c 2026-11-11)'
            or output['runtime'] != receipt['toolchain']['compactRuntime']):
        raise SystemExit('Compact output differs from the type-sensitive recorded observations')
if native != Path('-'):
    for name, relative in artifacts.items():
        check(native / relative, receipt['sha256'][name])
PY
}

mkdir -p "$shared_root/build/experiments"
scratch_dirs=()
cleanup() { for directory in "${scratch_dirs[@]}"; do rm -rf -- "$directory"; done; }
trap cleanup EXIT

for pass in first second; do
  scratch=$(mktemp -d "$shared_root/build/experiments/2248-record-set-$pass.XXXXXXXX")
  scratch_dirs+=("$scratch")
  source="$scratch/source"
  mkdir "$source"
  git -C "$repo_root" archive "$revision" | tar -x -C "$source"
  printf 'Replay pass: %s\n' "$pass"
  verify_pins "$source" - -
  cd "$source"
  lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
  node tests/compact/fixed-byte-record-set.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" \
    > "$scratch/compact.json"
  verify_pins "$source" "$scratch/compact.json" -
  lake env lean tests/FixedByteRecordSet.lean
  lake env lean --run NoctiumMain.lean compile tests/FixedByteRecordSet.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --output "$scratch/native"
  cp "$scratch/compact.json" "$scratch/native/compact.json"
  cmp "$scratch/compact.json" "$scratch/native/compact.json"
  verify_pins "$source" "$scratch/compact.json" "$scratch/native"

  tampered="$scratch/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['sha256']['nativeZkir'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  original_receipt=$receipt
  receipt=$tampered
  if verify_pins "$source" "$scratch/compact.json" "$scratch/native" \
      > "$scratch/tampered.stdout" 2> "$scratch/tampered.stderr"; then
    printf 'Changed native relation digest passed verification.\n' >&2
    exit 1
  fi
  receipt=$original_receipt
  grep -Fq 'pin mismatch: FixedByteRecordSet.update.zkir:' "$scratch/tampered.stderr"
  printf 'Changed native relation digest rejected before page test.\n'

  NOCTIUM_FIXED_BYTE_RECORD_SET_PAGE_DIR="$scratch/native" \
    cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
      --no-default-features --features zkir-321 --test collection_reads \
      source_emitted_fixed_byte_record_set_pages_match_compact -- --ignored --exact
  cd "$repo_root"
  rm -rf -- "$scratch"
  scratch_dirs=()
done
printf 'Two clean fixed-byte record Set page replay passes completed.\n'
