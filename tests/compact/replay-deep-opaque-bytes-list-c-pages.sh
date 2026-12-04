#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/deep-opaque-bytes-list-c-pages-receipt.json"
replay_revision=80d665911d052117543d1bcaf9c81d0e1539e921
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
[[ $(lake env lean --version) == 'Lean (version 4.35.0,'* ]]
[[ $(cargo +1.100.0 --version) == 'cargo 1.100.0'* ]]

verify_pins() {
  python3 - "$1" "$2" "$3" "$4" "$compactc" "$runtime" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
source, compact_output, native, compactc, runtime = map(Path, sys.argv[2:])
compact = receipt['compact']
noctium = receipt['noctium']
sources = {
    compact['source']: compact['sourceSha256'],
    compact['oracleRunner']: compact['oracleRunnerSha256'],
    noctium['source']: noctium['sourceSha256'],
    noctium['test']: noctium['testSha256'],
}
if set(sources) != {
    'tests/compact/DeepOpaqueBytesList.compact',
    'tests/compact/deep-opaque-bytes-list.mjs',
    'tests/DeepOpaqueBytesList.lean',
    'runtime/tests/deep_opaque_bytes_list.rs',
} or noctium['pagePlan'] != 'DeepOpaqueBytesList.inspect.impact.json':
    raise SystemExit('receipt pin inventory differs from four sources and selected inspect plan')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for relative, expected in sources.items():
    check(source / relative, expected)
check(compactc, compact['compilerSha256'])
check(runtime / 'package.json', compact['runtimePackageSha256'])
if compact_output != Path('-'):
    check(compact_output, compact['oracleOutputSha256'])
if native != Path('-'):
    check(native / noctium['pagePlan'], noctium['pagePlanSha256'])
PY
}

mkdir -p "$repo_root/build/experiments"
scratch=$(mktemp -d "$repo_root/build/experiments/2219-deep-opaque-bytes-c.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

for pass in first second; do
  fresh="$scratch/$pass"
  source="$fresh/source"
  native="$fresh/native"
  mkdir -p "$source"
  git -C "$repo_root" archive "$replay_revision" | tar -xf - -C "$source"
  printf 'Replay pass: %s\n' "$pass"
  verify_pins "$receipt" "$source" - -
  cd "$source"
  lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Backend.Impact Noctium.Backend.Zkir
  lake env lean tests/DeepOpaqueBytesList.lean
  node tests/compact/deep-opaque-bytes-list.mjs "$compactc" "$runtime" > "$fresh/compact.json"
  lake env lean --run NoctiumMain.lean compile tests/DeepOpaqueBytesList.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --output "$native"
  verify_pins "$receipt" "$source" "$fresh/compact.json" "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['noctium']['pagePlanSha256'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$source" "$fresh/compact.json" "$native" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed inspect plan digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: DeepOpaqueBytesList.inspect.impact.json:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed inspect plan digest rejected before native test.'

  NOCTIUM_DEEP_OPAQUE_BYTES_LIST_DIR="$native" \
  NOCTIUM_DEEP_OPAQUE_BYTES_LIST_COMPACT="$fresh/compact.json" \
    cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
      --no-default-features --features zkir-321 --test deep_opaque_bytes_list \
      deep_opaque_bytes_list_matches_compact_and_preserves_the_sibling_group \
      -- --ignored --exact
  cd "$repo_root"
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean deep OpaqueBytes C List page replay passes completed.'
