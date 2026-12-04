#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/guarded-nested-history-c-pages-receipt.json"
replay_revision=6a8064bf2266ff1192035b1bce585409243bc390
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
  python3 - "$1" "$2" "$3" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
source, native = map(Path, sys.argv[2:])
sources = receipt['sourceSha256']
selected = receipt['selectedNativeSha256']
expected_sources = {
    'tests/GuardedNestedHistory.lean',
    'tests/compact/GuardedNestedHistory.compact',
    'tests/compact/guarded-nested-history.mjs',
    'runtime/tests/guarded_nested_history.rs',
}
expected_selected = {'noctium.json'} | {
    f'GuardedNestedHistory.{name}.{suffix}'
    for name in ('setup', 'append', 'guardedClear', 'inspect')
    for suffix in ('impact.json', 'zkir')
}
if set(sources) != expected_sources or set(selected) != expected_selected:
    raise SystemExit('receipt pin inventory differs from four inputs and nine selected artifacts')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for relative, expected in sources.items():
    check(source / relative, expected)
if native != Path('-'):
    for relative, expected in selected.items():
        check(native / relative, expected)
PY
}

mkdir -p "$repo_root/build/experiments"
scratch=$(mktemp -d "$repo_root/build/experiments/2208-guarded-history-c.XXXXXXXX")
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
  [[ $(lake env lean --version) == 'Lean (version 4.35.0,'* ]]
  lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
  lake env lean tests/GuardedNestedHistory.lean
  node tests/compact/guarded-nested-history.mjs "$compactc" "$runtime" > "$fresh/compact.json"
  lake env lean --run NoctiumMain.lean compile tests/GuardedNestedHistory.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$native"
  verify_pins "$receipt" "$source" "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['selectedNativeSha256']['GuardedNestedHistory.inspect.zkir'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$source" "$native" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed inspect relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: GuardedNestedHistory.inspect.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed inspect relation digest rejected before native test.'

  NOCTIUM_GUARDED_NESTED_HISTORY_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test guarded_nested_history guarded_nested_history_clear_and_read_match_compact \
    -- --ignored --exact
  cd "$repo_root"
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean guarded historic Merkle C page replay passes completed.'
