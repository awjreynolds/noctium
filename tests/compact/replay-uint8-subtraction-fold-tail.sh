#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/uint8-subtraction-fold-tail-receipt.json"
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
  python3 - "${2:-$receipt}" "$repo_root" "$1" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
root, native = map(Path, sys.argv[2:])
sources = {
    'tests/Uint8SubtractionFoldTail.lean',
    'tests/compact/Uint8SubtractionFoldTail.compact',
    'tests/compact/uint8-subtraction-fold-tail.mjs',
    'runtime/tests/uint8_subtraction_fold_tail.rs',
}
artifacts = {
    'Uint8SubtractionFoldTail.run.impact.json',
    'Uint8SubtractionFoldTail.run.witness.control.json',
    'Uint8SubtractionFoldTail.run.witness.json',
    'Uint8SubtractionFoldTail.run.zkir',
    'noctium.json',
}
if set(receipt['sourceSha256']) != sources or set(receipt['selectedNativeSha256']) != artifacts:
    raise SystemExit('receipt pin inventory differs from four sources and five artifacts')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for name in sorted(sources):
    check(root / name, receipt['sourceSha256'][name])
if native != Path('-'):
    for name in sorted(artifacts):
        check(native / name, receipt['selectedNativeSha256'][name])
PY
}

verify_pins -
lake build Noctium.Frontend Noctium.Compiler Noctium.Cli
mkdir -p build/experiments
scratch=$(mktemp -d "$repo_root/build/experiments/2222-uint8-fold-tail.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

for pass in first second; do
  fresh="$scratch/$pass"
  native="$fresh/native"
  mkdir "$fresh"
  printf 'Replay pass: %s\n' "$pass"
  lake env lean tests/Uint8SubtractionFoldTail.lean
  node tests/compact/uint8-subtraction-fold-tail.mjs "$compactc" "$runtime"
  lake env lean --run NoctiumMain.lean compile tests/Uint8SubtractionFoldTail.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$native"
  verify_pins "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['selectedNativeSha256']['Uint8SubtractionFoldTail.run.zkir'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$native" "$tampered" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed run relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: Uint8SubtractionFoldTail.run.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed run relation digest rejected before native test.'

  NOCTIUM_UINT8_SUBTRACTION_FOLD_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test uint8_subtraction_fold_tail uint8_fold_stops_before_tail_on_either_underflow \
    -- --ignored --exact
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean Uint8 fold-tail replay passes completed.'
