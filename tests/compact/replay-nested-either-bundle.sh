#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/nested-either-bundle-receipt.json"
revision=ce926d671083f8b53628c38803621c99d195ba80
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
if receipt['replay']['revision'] != 'ce926d671083f8b53628c38803621c99d195ba80':
    raise SystemExit('replay revision changed')
source_paths = {
    'lean': 'tests/CompositeEitherInput.lean',
    'compact': 'tests/compact/CompositeEitherInput.compact',
    'compactOracle': 'tests/fixtures/nested-either-bundle-reference.json',
    'profile': 'profiles/midnight-ledger-9-zkir-3.2.1-target.json',
}
native_paths = {
    'metadata': 'noctium.json',
    'plan': 'CompositeEitherInput.echoNested.impact.json',
    'circuit': 'CompositeEitherInput.echoNested.zkir',
    'binding': 'CompositeEitherInput.echoNested.witness.json',
    'control': 'CompositeEitherInput.echoNested.witness.control.json',
}
sibling_paths = {
    'siblingWitnessBinding': 'CompositeEitherInput.echo.witness.json',
    'siblingWitnessControl': 'CompositeEitherInput.echo.witness.control.json',
}
if set(receipt['sourceSha256']) != set(source_paths):
    raise SystemExit('source pin inventory differs from four inputs')
if set(receipt['artifactSha256']) != set(native_paths):
    raise SystemExit('native pin inventory differs from five selected artifacts')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for key, relative in source_paths.items():
    check(source / relative, receipt['sourceSha256'][key])
if native != Path('-'):
    for key, relative in native_paths.items():
        check(native / relative, receipt['artifactSha256'][key])
    for key, relative in sibling_paths.items():
        observation = receipt['observations'][key]
        path = native / relative
        check(path, observation['sha256'])
        if path.stat().st_size != observation['bytes']:
            raise SystemExit(f'sibling witness length mismatch: {relative}')
if compact != Path('-'):
    oracle_path = source / source_paths['compactOracle']
    if compact.read_bytes() != oracle_path.read_bytes():
        raise SystemExit('exact Compact oracle differs from reference bytes')
    oracle = json.loads(compact.read_text())
    encode = lambda value: json.dumps(value, sort_keys=True, separators=(',', ':'))
    expected_leaves = receipt['observations']['orderedLeafRolesAndTypes']
    for actual, expected, label in (
        (oracle['argument']['leaves'], expected_leaves, 'argument leaves'),
        (oracle['result']['leaves'], expected_leaves, 'result leaves'),
        (oracle['argument']['name'], receipt['observations']['argument'], 'argument name'),
    ):
        # Canonical JSON distinguishes values with different JSON types.
        if encode(actual) != encode(expected):
            raise SystemExit(f'Compact observation mismatch: {label}')
    if oracle['compiler'] != receipt['toolchain']['compactCompiler']:
        raise SystemExit('Compact compiler identity mismatch')
    if oracle['runtime'] != receipt['toolchain']['compactRuntime']:
        raise SystemExit('Compact runtime identity mismatch')
PY
}

mkdir -p "$repo_root/build/experiments"
scratch=$(mktemp -d "$repo_root/build/experiments/2233-nested-either-bundle.XXXXXXXX")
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
  lake env lean tests/CompositeEitherInput.lean
  node tests/compact/nested-either-bundle.mjs "$compactc" "$runtime" > "$fresh/compact.json"
  node tests/compact/composite-either-input.mjs "$compactc" "$runtime" > "$fresh/compact-cases.txt"
  lake env lean --run NoctiumMain.lean compile tests/CompositeEitherInput.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$native"
  verify_pins "$receipt" "$source" "$native" "$fresh/compact.json"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['artifactSha256']['circuit'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$source" "$native" "$fresh/compact.json" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed echoNested relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: CompositeEitherInput.echoNested.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed echoNested relation digest rejected before native tests.'

  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['observations']['orderedLeafRolesAndTypes'][0][1] = False
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$source" "$native" "$fresh/compact.json" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Boolean leaf type passed exact JSON verification.' >&2
    exit 1
  fi
  grep -Fq 'Compact observation mismatch: argument leaves' "$fresh/tampered.stderr"
  printf '%s\n' 'Boolean leaf type rejected before native tests.'

  NOCTIUM_COMPOSITE_EITHER_INPUT_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test composite_either_input -- --ignored
  NOCTIUM_COMPOSITE_EITHER_INPUT_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test artifacts nested_either_interface_matches_authenticated_bundle \
    -- --ignored --exact
  cd "$repo_root"
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean nested Either bundle replay passes completed.'
