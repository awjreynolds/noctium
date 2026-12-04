#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/named-constructor-bundle-receipt.json"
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
  python3 - "${3:-$receipt}" "$repo_root" "$1" "$2" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
root, compact_output, native = map(Path, sys.argv[2:])
sources = {
    'lean': 'tests/NamedCompositeConstructor.lean',
    'compact': 'tests/compact/NamedCompositeConstructor.compact',
    'compactRunner': 'tests/compact/named-composite-constructor.mjs',
    'compactOracle': 'tests/fixtures/named-composite-constructor-bundle-reference.json',
    'profile': 'profiles/midnight-ledger-9-zkir-3.2.1-target.json',
}
artifacts = {
    'metadata': 'noctium.json',
    'plan': 'NamedCompositeConstructor.inspect.impact.json',
    'circuit': 'NamedCompositeConstructor.inspect.zkir',
}
generated = {
    'contractInfo': 'compactContractInfoSha256',
    'callableDeclaration': 'compactDeclarationSha256',
}
if (set(receipt['sourceSha256']) != set(sources) or
    set(receipt['artifactSha256']) != set(artifacts) or
    set(receipt['compactGeneratedSha256']) != set(generated)):
    raise SystemExit('receipt pin inventory differs from five sources, two Compact outputs and three artifacts')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for name, relative in sources.items():
    check(root / relative, receipt['sourceSha256'][name])
if compact_output != Path('-'):
    oracle_bytes = (root / sources['compactOracle']).read_bytes()
    if compact_output.read_bytes() != oracle_bytes:
        raise SystemExit('Compact output differs from the retained oracle')
    oracle = json.loads(oracle_bytes)
    for name, field in generated.items():
        if oracle[field] != receipt['compactGeneratedSha256'][name]:
            raise SystemExit(f'Compact generated pin mismatch: {name}')
    if oracle['inspect'] != receipt['result']['compactInspect'] or oracle['rejectedInputs'] != 7:
        raise SystemExit('Compact result differs from retained observations')
if native != Path('-'):
    for name, relative in artifacts.items():
        check(native / relative, receipt['artifactSha256'][name])
PY
}

verify_pins - -
lake build Noctium.Frontend Noctium.Compiler Noctium.Cli
mkdir -p build/experiments
scratch=$(mktemp -d "$repo_root/build/experiments/2221-named-constructor.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

for pass in first second; do
  fresh="$scratch/$pass"
  native="$fresh/native"
  mkdir "$fresh"
  printf 'Replay pass: %s\n' "$pass"
  lake env lean tests/NamedCompositeConstructor.lean
  node tests/compact/named-composite-constructor.mjs "$compactc" "$runtime" > "$fresh/compact.json"
  lake env lean --run NoctiumMain.lean compile tests/NamedCompositeConstructor.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --output "$native"
  verify_pins "$fresh/compact.json" "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['artifactSha256']['circuit'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$fresh/compact.json" "$native" "$tampered" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed inspect relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: NamedCompositeConstructor.inspect.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed inspect relation digest rejected before native tests.'

  NOCTIUM_NAMED_COMPOSITE_CONSTRUCTOR_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test named_composite_constructor named_composite_constructor_preserves_one_checked_argument \
    -- --ignored --exact
  NOCTIUM_NAMED_COMPOSITE_CONSTRUCTOR_DIR="$fresh" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test artifacts named_constructor_projections_bind_inspect_bundle \
    -- --ignored --exact
  rm -rf -- "$fresh"
done
python3 scripts/check-compact-capability-register.py
printf '%s\n' 'Two clean named constructor bundle replay passes completed.'
