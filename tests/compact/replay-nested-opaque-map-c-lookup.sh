#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/nested-opaque-map-c-lookup-receipt.json"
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
  python3 - "${3:-$receipt}" "$repo_root" "$1" "$2" "$compactc" "$runtime" <<'PY'
import hashlib
import json
from pathlib import Path
import re
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
root, compact_output, native, compactc, runtime = map(Path, sys.argv[2:])
pins = receipt['sha256']
sources = {
    'leanSource': 'tests/NestedOpaqueMap.lean',
    'compactSource': 'tests/compact/NestedOpaqueMap.compact',
    'compactRunner': 'tests/compact/nested-opaque-map.mjs',
    'rustTest': 'runtime/tests/nested_opaque_map.rs',
}
artifacts = {
    'storeDeepStringPlan': 'NestedOpaqueMap.storeDeepString.impact.json',
    'storeDeepStringZkir': 'NestedOpaqueMap.storeDeepString.zkir',
    'readDeepStringPlan': 'NestedOpaqueMap.readDeepString.impact.json',
    'readDeepStringZkir': 'NestedOpaqueMap.readDeepString.zkir',
}
states = {
    'beforeOverwriteTaggedState': 'before_overwrite',
    'afterOverwriteTaggedState': 'after_overwrite',
}
if set(pins) != set(sources) | set(artifacts) | set(states) | {'compactOutput'}:
    raise SystemExit('receipt pin inventory differs from four sources, oracle, four artifacts and two states')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for name, relative in sources.items():
    check(root / relative, pins[name])
check(compactc, receipt['toolchains']['compactCompilerSha256'])
check(runtime / 'package.json', receipt['toolchains']['compactRuntimePackageSha256'])
test_source = (root / sources['rustTest']).read_text()
for name, snapshot in states.items():
    digests = re.findall(
        rf'(?m)^\s*assert_eq!\(\s*artifacts::digest\(&{snapshot}\.state\),\s*'
        r'"([0-9a-f]{64})"\s*\);',
        test_source,
    )
    if digests != [pins[name]]:
        raise SystemExit(f'tagged-state digest mismatch in native control: {name}')
if compact_output != Path('-'):
    check(compact_output, pins['compactOutput'])
if native != Path('-'):
    for name, relative in artifacts.items():
        check(native / relative, pins[name])
PY
}

verify_pins - -
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
mkdir -p build/experiments
scratch=$(mktemp -d "$repo_root/build/experiments/2225-nested-opaque-map.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

for pass in first second; do
  fresh="$scratch/$pass"
  native="$fresh/native"
  mkdir "$fresh"
  printf 'Replay pass: %s\n' "$pass"
  lake env lean tests/NestedOpaqueMap.lean
  node tests/compact/nested-opaque-map.mjs "$compactc" "$runtime" "$fresh/compact.json"
  lake env lean --run NoctiumMain.lean compile tests/NestedOpaqueMap.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --output "$native"
  verify_pins "$fresh/compact.json" "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['sha256']['readDeepStringZkir'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$fresh/compact.json" "$native" "$tampered" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed readDeepString relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: NestedOpaqueMap.readDeepString.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed readDeepString relation digest rejected before native test.'

  NOCTIUM_NESTED_OPAQUE_MAP_DIR="$native" \
  NOCTIUM_NESTED_OPAQUE_MAP_COMPACT_JSON="$fresh/compact.json" \
    cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
      --no-default-features --features zkir-321 --test nested_opaque_map \
      nested_opaque_maps_match_compact_and_bind_exact_compress_payloads -- --ignored --exact
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean nested opaque Map C lookup replay passes completed.'
