#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/nested-two-parent-record-map-size-abi-receipt.json"
revision=d009272fdfa9ef491095ac5a393c5d9ba3d561c0
compactc=${COMPACTC_0361:-$main_checkout/build/experiments/1647-immediate-merge/compact-bin/compactc}
runtime=${COMPACT_RUNTIME_0210:-$main_checkout/build/experiments/1638/compact/node_modules/@midnight-ntwrk/compact-runtime}
export CARGO_HOME=${CARGO_HOME:-$main_checkout/build/toolchains/cargo}
export RUSTUP_HOME=${RUSTUP_HOME:-$main_checkout/build/toolchains/rustup}
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$main_checkout/runtime/target}
export LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-$main_checkout/.lake/artifact-cache}
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
export PATH="$CARGO_HOME/bin:$PATH"
cd "$repo_root"

[[ $compactc == /* && $runtime == /* ]]
[[ $("$compactc" --version) == '0.36.1 (7fa3a117c 2026-11-11)' ]]
[[ $(node -p "require(process.argv[1]).version" "$runtime/package.json") == 0.21.0 ]]
[[ $(cargo +1.100.0 --version) == 'cargo 1.100.0'* ]]

verify_pins() {
  python3 - "$1" "$2" "$3" "$4" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
source, native, compact = map(Path, sys.argv[2:])
replay = receipt['replay']
if replay['revision'] != 'd009272fdfa9ef491095ac5a393c5d9ba3d561c0':
    raise SystemExit('replay revision changed')
sources = replay['sourceSha256']
selected = replay['selectedNativeSha256']
expected_sources = {
    'tests/NestedTwoParentRecordKeyValues.lean': 'lean',
    'tests/compact/NestedTwoParentRecordKeyValues.compact': 'compactSource',
    'tests/compact/nested-two-parent-record-key-values.mjs': 'compactRunner',
    'runtime/tests/nested_two_parent_record_map_size_abi.rs': 'rustSizeTest',
}
expected_selected = {'noctium.json': 'noctiumManifest'}
for operation in ('store', 'remove', 'lookup'):
    expected_selected[f'NestedTwoParentRecordKeyValues.{operation}.impact.json'] = f'{operation}Plan'
    expected_selected[f'NestedTwoParentRecordKeyValues.{operation}.zkir'] = f'{operation}Zkir'
if set(sources) != set(expected_sources) or set(selected) != set(expected_selected):
    raise SystemExit('receipt pin inventory differs from four sources and seven native artifacts')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for relative, key in expected_sources.items():
    if sources[relative] != receipt['sha256'][key]:
        raise SystemExit(f'historical source pin changed: {relative}')
    check(source / relative, sources[relative])

if native != Path('-'):
    for relative, key in expected_selected.items():
        if selected[relative] != receipt['sha256'][key]:
            raise SystemExit(f'historical native pin changed: {relative}')
        check(native / relative, selected[relative])

if compact != Path('-'):
    check(compact, receipt['sha256']['compactResult'])
    oracle = json.loads(compact.read_text())
    if oracle['compact'] != receipt['toolchains']['compactCompiler']:
        raise SystemExit('Compact compiler identity differs from receipt')
    if oracle['runtime'] != receipt['toolchains']['compactRuntime']:
        raise SystemExit('Compact runtime identity differs from receipt')
    encode = lambda value: json.dumps(value, sort_keys=True, separators=(',', ':'))
    for observed_name, retained_name in (
        ('initial', 'afterStore'), ('overwritten', 'afterOverwrite'), ('removed', 'afterRemove')
    ):
        observed = oracle['counts'][observed_name]
        retained = receipt['counts'][retained_name]
        # Canonical JSON keeps booleans and numbers distinct, unlike Python ==.
        if encode(observed) != encode(retained):
            raise SystemExit(f'Compact count mismatch: {observed_name}')
PY
}

mkdir -p "$repo_root/build/experiments"
scratch=$(mktemp -d "$repo_root/build/experiments/2238-two-parent-size.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

for pass in first second; do
  fresh="$scratch/$pass"
  source="$fresh/source"
  native="$fresh/native"
  mkdir -p "$source"
  git -C "$repo_root" archive "$revision" | tar -xf - -C "$source"
  printf 'Replay pass: %s\n' "$pass"
  verify_pins "$receipt" "$source" - -
  cd "$source"
  [[ $(lake env lean --version) == 'Lean (version 4.35.0,'* ]]
  lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
  lake env lean tests/NestedTwoParentRecordKeyValues.lean
  node tests/compact/nested-two-parent-record-key-values.mjs "$compactc" "$runtime" > "$fresh/compact.json"
  lake env lean --run NoctiumMain.lean compile tests/NestedTwoParentRecordKeyValues.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$native"
  verify_pins "$receipt" "$source" "$native" "$fresh/compact.json"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['replay']['selectedNativeSha256']['NestedTwoParentRecordKeyValues.store.zkir'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$source" "$native" "$fresh/compact.json" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed store relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'historical native pin changed: NestedTwoParentRecordKeyValues.store.zkir' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed store relation digest rejected before native test.'

  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['counts']['afterStore']['root'] = True
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$source" "$native" "$fresh/compact.json" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Boolean count passed exact JSON verification.' >&2
    exit 1
  fi
  grep -Fq 'Compact count mismatch: initial' "$fresh/tampered.stderr"
  printf '%s\n' 'Boolean count rejected before native test.'

  NOCTIUM_TWO_PARENT_RECORD_KEY_VALUES_DIR="$native" \
    NOCTIUM_TWO_PARENT_RECORD_KEY_VALUES_COMPACT="$fresh/compact.json" \
    cargo +1.100.0 test --locked --offline \
      --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
      --test nested_two_parent_record_map_size_abi \
      two_parent_record_map_size_matches_compact_and_rejects_missing_paths \
      -- --ignored --exact
  cd "$repo_root"
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean two-parent record Map C size replay passes completed.'
