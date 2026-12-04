#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/narrow-byte-packing-receipt.json"
revision=7272976b7868b5eb5e06d813e3c48af4d51afc87
compactc=${COMPACTC_0361:?Set COMPACTC_0361 to the pinned Compact 0.36.1 compiler}
runtime=${COMPACT_RUNTIME_0210:?Set COMPACT_RUNTIME_0210 to the pinned Compact Runtime 0.21.0 package}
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
  python3 - "$1" "$2" "$3" "$4" "$5" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
source, compact_generated, native, compact_result = map(Path, sys.argv[2:])
if receipt['replay']['revision'] != '7272976b7868b5eb5e06d813e3c48af4d51afc87':
    raise SystemExit('replay revision changed')
source_paths = {
    'lean': 'tests/NarrowBytePacking.lean',
    'compact': 'tests/compact/NarrowBytePacking.compact',
    'profile': 'profiles/midnight-ledger-9-zkir-3.2.1-target.json',
    'compactRunner': 'tests/compact/narrow-byte-packing.mjs',
    'compactOracle': 'tests/narrow-byte-packing-evidence.json',
    'nativeTest': 'runtime/tests/narrow_byte_packing.rs',
}
compact_paths = {
    'contractInfo': 'compiler/contract-info.json',
    'callableDeclaration': 'contract/index.d.ts',
}
native_paths = {
    'metadata': 'noctium.json',
    'plan': 'NarrowBytePacking.inspect.impact.json',
    'circuit': 'NarrowBytePacking.inspect.zkir',
    'witnessControl': 'NarrowBytePacking.inspect.witness.control.json',
    'witness': 'NarrowBytePacking.inspect.witness.json',
}
for name, expected in (
    ('sourceSha256', source_paths),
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
    if encode(oracle['input']) != encode(receipt['result']['input']):
        raise SystemExit('Compact input observation mismatch')
    if bytes(oracle['output']).hex() != receipt['result']['packedHex']:
        raise SystemExit('Compact packed bytes observation mismatch')
    if oracle['compiler'] != receipt['toolchain']['compactCompiler']:
        raise SystemExit('Compact compiler identity mismatch')
    if oracle['runtime'] != receipt['toolchain']['compactRuntime']:
        raise SystemExit('Compact runtime identity mismatch')
PY
}

mkdir -p "$repo_root/build/experiments"
scratch=$(mktemp -d "$repo_root/build/experiments/2234-narrow-byte-packing.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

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
  lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
  lake env lean tests/NarrowBytePacking.lean
  "$compactc" --skip-zk tests/compact/NarrowBytePacking.compact "$compact_generated"
  node tests/compact/narrow-byte-packing.mjs "$compactc" "$runtime" > "$fresh/compact.json"
  lake env lean --run NoctiumMain.lean compile tests/NarrowBytePacking.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$native"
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
  grep -Fq 'pin mismatch: NarrowBytePacking.inspect.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed inspect relation digest rejected before native test.'

  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['result']['input'][0] = 7
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$source" "$compact_generated" "$native" "$fresh/compact.json" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Numeric input passed exact JSON verification.' >&2
    exit 1
  fi
  grep -Fq 'Compact input observation mismatch' "$fresh/tampered.stderr"
  printf '%s\n' 'Numeric input rejected before native test.'

  NOCTIUM_NARROW_BYTE_PACKING_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test narrow_byte_packing narrow_tuple_packing_matches_compact_and_binds_output \
    -- --ignored --exact
  cd "$repo_root"
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean narrow byte packing replay passes completed.'
