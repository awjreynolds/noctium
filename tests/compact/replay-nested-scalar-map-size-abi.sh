#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/nested-scalar-map-size-abi-receipt.json"
revision=ec5a0d09658eacb405b1be57d4fdb90465210a3e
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
if replay['revision'] != 'ec5a0d09658eacb405b1be57d4fdb90465210a3e':
    raise SystemExit('replay revision changed')
historical = json.loads((source / 'docs/development/nested-scalar-map-size-abi-receipt.json').read_text())
if {key: value for key, value in receipt.items() if key != 'replay'} != historical:
    raise SystemExit('historical receipt fields changed')
sources = replay['sourceSha256']
selected = replay['selectedNativeSha256']
expected_sources = {
    'tests/NestedMapSize.lean': 'lean',
    'tests/compact/NestedMapSize.compact': 'compactSource',
    'tests/compact/nested-map-size.mjs': 'compactRunner',
    'runtime/tests/structured_maps.rs': 'structuredMapsTest',
    'runtime/tests/nested_scalar_map_size_abi.rs': 'cSnapshotTest',
}
expected_selected = {'noctium.json': 'noctiumManifest'}
for operation, key in (
    ('initializeOwner', 'initialize'), ('put', 'put'),
    ('dropKey', 'dropKey'), ('count', 'count')
):
    expected_selected[f'NestedMapSize.{operation}.impact.json'] = f'{key}Plan'
    expected_selected[f'NestedMapSize.{operation}.zkir'] = f'{key}Zkir'
if set(sources) != set(expected_sources) or set(selected) != set(expected_selected):
    raise SystemExit('receipt inventory differs from five sources and nine native artifacts')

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
    if oracle['compactVersion'] != receipt['toolchains']['compactCompiler']:
        raise SystemExit('Compact compiler identity differs from receipt')
    if oracle['runtime'] != receipt['toolchains']['compactRuntime']:
        raise SystemExit('Compact runtime identity differs from receipt')
    observations = receipt['observations']
    observed = oracle['observations']
    if len(observations) != 5 or len(observed) != len(observations):
        raise SystemExit('Compact observation count differs from receipt')
    encode = lambda value: json.dumps(value, sort_keys=True, separators=(',', ':'))
    for retained, actual in zip(observations, observed):
        expected = {
            'stage': retained['stage'],
            'size': str(retained['selectedSize']),
            'isEmpty': retained['selectedEmpty'],
            'siblingSize': str(retained['siblingSize']),
            'siblingEmpty': False,
        }
        projection = {key: actual[key] for key in expected}
        if encode(projection) != encode(expected):
            raise SystemExit(f"Compact observation mismatch: {retained['stage']}")
    if encode({'inactive': oracle['inactive'], 'missingRejected': oracle['missingRejected']}) != encode({'inactive': '0', 'missingRejected': True}):
        raise SystemExit('Compact rejection control differs from receipt')
PY
}

mkdir -p "$repo_root/build/experiments"
scratch=$(mktemp -d "$repo_root/build/experiments/2247-scalar-map-size.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

for pass in first second; do
  fresh="$scratch/$pass"
  source="$fresh/source"
  native="$fresh/native"
  mkdir -p "$source" "$fresh/node_modules/@midnight-ntwrk"
  git -C "$repo_root" archive "$revision" | tar -xf - -C "$source"
  printf 'Replay pass: %s\n' "$pass"
  verify_pins "$receipt" "$source" - -
  cd "$source"
  [[ $(lake env lean --version) == 'Lean (version 4.35.0,'* ]]
  lake build noctium Noctium:shared
  lake env lean tests/NestedMapSize.lean
  "$compactc" --skip-zk tests/compact/NestedMapSize.compact "$fresh/compact"
  cp tests/compact/nested-map-size.mjs "$fresh/nested-map-size.mjs"
  ln -s "$runtime" "$fresh/node_modules/@midnight-ntwrk/compact-runtime"
  node "$fresh/nested-map-size.mjs" "$("$compactc" --version)" > "$fresh/compact.json"
  lake env lean --run NoctiumMain.lean compile tests/NestedMapSize.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --output "$native"
  verify_pins "$receipt" "$source" "$native" "$fresh/compact.json"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['replay']['selectedNativeSha256']['NestedMapSize.count.zkir'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$source" "$native" "$fresh/compact.json" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed count relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'historical native pin changed: NestedMapSize.count.zkir' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed count relation digest rejected before native tests.'

  NOCTIUM_NESTED_MAP_SIZE_DIR="$native" \
    NOCTIUM_NESTED_MAP_SIZE_COMPACT="$fresh/compact.json" \
    cargo +1.100.0 test --locked --offline \
      --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
      --test nested_scalar_map_size_abi \
      nested_scalar_map_size_and_emptiness_match_compact_snapshot \
      -- --ignored --exact
  NOCTIUM_NESTED_MAP_SIZE_DIR="$native" \
    NOCTIUM_NESTED_MAP_SIZE_COMPACT="$fresh/compact.json" \
    cargo +1.100.0 test --locked --offline \
      --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
      --test structured_maps nested_map_size_matches_compact_and_preserves_sibling \
      -- --ignored --exact
  cd "$repo_root"
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean nested scalar Map C size replay passes completed.'
