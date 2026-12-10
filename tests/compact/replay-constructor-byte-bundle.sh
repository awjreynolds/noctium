#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/constructor-byte-bundle-receipt.json"
revision=84ddc434a43d59123d1ed7227a246e13a56d2ac5
compactc=${COMPACTC_0361:?Set the absolute path to the Compact 0.36.1 launcher}
runtime=${COMPACT_RUNTIME_0210:?Set the absolute path to the installed Compact Runtime 0.21.0 package}
runtime_archive=${COMPACT_RUNTIME_ARCHIVE_0210:?Set the absolute path to the official Compact Runtime 0.21.0 archive}
export CARGO_HOME=${CARGO_HOME:-$main_checkout/build/toolchains/cargo}
export RUSTUP_HOME=${RUSTUP_HOME:-$main_checkout/build/toolchains/rustup}
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$main_checkout/runtime/target}
export LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-$main_checkout/.lake/artifact-cache}
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
export PATH="$CARGO_HOME/bin:$PATH"
cd "$repo_root"

if [[ $compactc != /* || $runtime != /* || $runtime_archive != /* ]]; then
  printf '%s\n' 'Use absolute paths for the Compact launcher, Runtime package and Runtime archive.' >&2
  exit 1
fi

check_tool_pin() {
  local expected
  expected=$(jq -er --arg key "$1" '.replay.toolSha256[$key]' "$receipt")
  printf '%s  %s\n' "$expected" "$2" | shasum -a 256 -c
}

verify_pins() {
  python3 - "$1" "$2" "$3" "$4" "$5" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
source, compact_generated, native, compact_result = map(Path, sys.argv[2:])
if receipt['replay']['revision'] != '84ddc434a43d59123d1ed7227a246e13a56d2ac5':
    raise SystemExit('replay revision changed')
source_paths = {
    'lean': 'tests/ConstructorBytePattern.lean',
    'compact': 'tests/compact/ConstructorBytePattern.compact',
    'compactRunner': 'tests/compact/constructor-byte-bundle.mjs',
    'compactOracle': 'tests/fixtures/constructor-byte-bundle-reference.json',
    'profile': 'profiles/midnight-ledger-9-zkir-3.2.1-target.json',
    'nativeTest': 'runtime/tests/artifacts.rs',
}
compiler_paths = {
    'frontend': 'Noctium/Frontend/Core.lean',
    'compiler': 'Noctium/Compiler.lean',
    'target': 'Noctium/Target.lean',
}
compact_paths = {
    'contractInfo': 'compiler/contract-info.json',
    'callableDeclaration': 'contract/index.d.ts',
}
native_paths = {
    'metadata': 'noctium.json',
    'plan': 'ConstructorBytePattern.inspect.impact.json',
    'circuit': 'ConstructorBytePattern.inspect.zkir',
}
for name, expected in (
    ('sourceSha256', source_paths),
    ('compilerModulesSha256', compiler_paths),
    ('compactGeneratedSha256', compact_paths),
    ('artifactSha256', native_paths),
):
    if set(receipt[name]) != set(expected):
        raise SystemExit(f'{name} inventory changed')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for key, relative in source_paths.items():
    check(source / relative, receipt['sourceSha256'][key])
for key, relative in compiler_paths.items():
    check(source / relative, receipt['compilerModulesSha256'][key])

if compact_generated != Path('-'):
    for key, relative in compact_paths.items():
        check(compact_generated / relative, receipt['compactGeneratedSha256'][key])
if native != Path('-'):
    for key, relative in native_paths.items():
        check(native / relative, receipt['artifactSha256'][key])
if compact_result != Path('-'):
    oracle_path = source / source_paths['compactOracle']
    if compact_result.read_bytes() != oracle_path.read_bytes():
        raise SystemExit('exact Compact oracle differs from reference bytes')
    oracle = json.loads(compact_result.read_text())
    encode = lambda value: json.dumps(value, sort_keys=True, separators=(',', ':'))
    for actual, expected, label in (
        (oracle['constructorType'], receipt['constructor']['compactCallableType'], 'constructor type'),
        (oracle['constructorBytes'], receipt['constructor']['bytes'], 'constructor bytes'),
        (oracle['inspect'], receipt['result']['compactInspect'], 'inspect output'),
        (oracle['wrongWidthRejected'], True, 'wrong-width rejection'),
    ):
        # Canonical JSON distinguishes booleans from numbers in receipt values.
        if encode(actual) != encode(expected):
            raise SystemExit(f'Compact observation mismatch: {label}')
PY
}

compact_dir=$(cd -P -- "${compactc%/*}/" && pwd -P)
compact_binary="$compact_dir/compactc.bin"
check_tool_pin compactLauncher "$compactc"
check_tool_pin compactBinary "$compact_binary"
check_tool_pin compactRuntimeArchive "$runtime_archive"

mkdir -p "$repo_root/build/experiments"
scratch=$(mktemp -d "$repo_root/build/experiments/2237-constructor-byte-bundle.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
tar -xzf "$runtime_archive" -C "$scratch"
if ! diff -qr "$scratch/package" "$runtime"; then
  printf 'Compact Runtime package differs from the pinned archive: %s\n' "$runtime" >&2
  exit 1
fi

# Preserve the launcher environment while calling the verified binary directly.
[[ $(PATH="$compact_dir:$PATH" "$compact_binary" --version) == "$(jq -er .toolchain.compactCompiler "$receipt")" ]]
jq -e --arg version "$(jq -er .toolchain.compactRuntime "$receipt")" \
  '.name == "@midnight-ntwrk/compact-runtime" and .version == $version' "$runtime/package.json" >/dev/null
[[ $(cargo +1.100.0 --version) == 'cargo 1.100.0'* ]]

node_executable=$(command -v node)
for pass in first second; do
  fresh="$scratch/$pass"
  source="$fresh/source"
  compact_generated="$fresh/compact-generated"
  native="$fresh/native"
  mkdir -p "$source"
  git -C "$repo_root" archive "$revision" | tar -xf - -C "$source"
  printf 'Replay pass: %s\n' "$pass"
  verify_pins "$receipt" "$source" - - -
  cd "$source"
  [[ $(lake env lean --version) == 'Lean (version 4.35.0,'* ]]
  lake build noctium Noctium:shared
  lake env lean tests/ConstructorBytePattern.lean
  PATH="$compact_dir:$PATH" "$compact_binary" --skip-zk tests/compact/ConstructorBytePattern.compact "$compact_generated"
  PATH="$compact_dir:$PATH" "$node_executable" tests/compact/constructor-byte-bundle.mjs "$compact_binary" "$runtime" > "$fresh/compact.json"
  lake env lean --run NoctiumMain.lean compile tests/ConstructorBytePattern.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --output "$native"
  verify_pins "$receipt" "$source" "$compact_generated" "$native" "$fresh/compact.json"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['artifactSha256']['circuit'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$source" "$compact_generated" "$native" "$fresh/compact.json" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed inspect relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: ConstructorBytePattern.inspect.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed inspect relation digest rejected before native test.'

  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['constructor']['bytes'][0] = True
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$source" "$compact_generated" "$native" "$fresh/compact.json" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Boolean byte passed exact JSON verification.' >&2
    exit 1
  fi
  grep -Fq 'Compact observation mismatch: constructor bytes' "$fresh/tampered.stderr"
  printf '%s\n' 'Boolean byte rejected before native test.'

  NOCTIUM_CONSTRUCTOR_BYTE_BUNDLE_DIR="$fresh" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test artifacts byte_constructor_metadata_binds_inspect_bundle \
    -- --ignored --exact
  cd "$repo_root"
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean historical constructor byte bundle replay passes completed.'
