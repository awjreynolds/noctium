#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/crossed-tuple-uint-equality-receipt.json"
replay_revision=91cb3bb2f4f9fa17758156b0e593e70fae4d25c7
compactc=${COMPACTC_0361:-$main_checkout/build/experiments/1647-immediate-merge/compact-bin/compactc}
runtime=${COMPACT_RUNTIME_0210:-$main_checkout/build/experiments/1647-immediate-merge/compact-runtime/package}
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
  python3 - "$1" "$2" "$3" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
source, native = map(Path, sys.argv[2:])
inputs = {
    'authoring': 'Noctium/Authoring.lean',
    'lean': 'tests/CrossedTupleUIntEquality.lean',
    'compact': 'tests/compact/CrossedTupleUIntEquality.compact',
    'compactRunner': 'tests/compact/crossed-tuple-uint-equality.mjs',
    'nativeTest': 'runtime/tests/crossed_tuple_uint_equality.rs',
    'profile': 'profiles/midnight-ledger-9-zkir-3.2.1-target.json',
}
outputs = {
    'narrowFirstPlan': 'CrossedTupleUIntEquality.narrowFirst.impact.json',
    'narrowFirstRelation': 'CrossedTupleUIntEquality.narrowFirst.zkir',
    'wideFirstPlan': 'CrossedTupleUIntEquality.wideFirst.impact.json',
    'wideFirstRelation': 'CrossedTupleUIntEquality.wideFirst.zkir',
}
if set(receipt['sourceSha256']) != set(inputs) or set(receipt['artifactSha256']) != set(outputs):
    raise SystemExit('receipt pin inventory differs from six inputs and four outputs')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for name, relative in inputs.items():
    check(source / relative, receipt['sourceSha256'][name])
if native != Path('-'):
    for name, relative in outputs.items():
        check(native / relative, receipt['artifactSha256'][name])
PY
}

mkdir -p "$repo_root/build/experiments"
scratch=$(mktemp -d "$repo_root/build/experiments/2211-crossed-tuple.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

for pass in first second; do
  fresh="$scratch/$pass"
  source="$fresh/source"
  native="$fresh/native"
  mkdir -p "$source"
  git -C "$repo_root" archive "$replay_revision" | tar -xf - -C "$source"
  printf 'Replay pass: %s\n' "$pass"
  verify_pins "$receipt" "$source" -
  cd "$source"
  lake build noctium Noctium:shared
  lake env lean tests/CrossedTupleUIntEquality.lean
  lake env lean tests/StructuralEqualityWidening.lean
  lake env lean tests/VectorTupleEquality.lean
  node tests/compact/crossed-tuple-uint-equality.mjs "$compactc" "$runtime" > "$fresh/compact.json"
  node tests/compact/vector-tuple-equality.mjs "$compactc" "$runtime" > "$fresh/vector-control.json"
  lake env lean --run NoctiumMain.lean compile tests/CrossedTupleUIntEquality.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$native"
  verify_pins "$receipt" "$source" "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['artifactSha256']['narrowFirstRelation'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$source" "$native" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed narrowFirst relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: CrossedTupleUIntEquality.narrowFirst.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed narrowFirst relation digest rejected before native test.'

  NOCTIUM_CROSSED_TUPLE_UINT_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test crossed_tuple_uint_equality compatible_tuple_orders_match_native_relation \
    -- --ignored --exact
  cd "$repo_root"
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean crossed-tuple equality replay passes completed.'
