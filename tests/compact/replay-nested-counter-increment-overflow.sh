#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/nested-counter-increment-overflow-receipt.json"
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
    'tests/CounterAmounts.lean',
    'tests/compact/CounterAmounts.compact',
    'tests/compact/counter-amounts.mjs',
    'runtime/tests/counter_amounts.rs',
}
artifacts = {'CounterAmounts.apply.impact.json', 'CounterAmounts.apply.zkir'}
if set(receipt['sourceSha256']) != sources or set(receipt['selectedNativeSha256']) != artifacts:
    raise SystemExit('receipt pin inventory differs from four sources and two artifacts')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for name in sorted(sources):
    check(root / name, receipt['sourceSha256'][name])
if compact_output != Path('-'):
    observed = json.loads(compact_output.read_text())
    recorded = receipt['compactResult']
    overflow = observed['nestedOverflow']
    underflow = observed['nestedUnderflow']
    if (overflow['accepted'] != recorded['positiveAfter'] or
        overflow['before'] != recorded['overflowBefore'] or
        overflow['diagnostic'] != recorded['overflowDiagnostic'] or
        overflow['rejected'] is not True or
        overflow['completeStatePreserved'] != recorded['overflowStateFrameUnchanged'] or
        underflow['rejected'] is not True or
        underflow['completeStatePreserved'] is not True or
        observed['nestedToZero']['result'] != ['9', '0']):
        raise SystemExit('Compact counter observations differ from the retained receipt')
if native != Path('-'):
    for name in sorted(artifacts):
        check(native / name, receipt['selectedNativeSha256'][name])
PY
}

verify_pins - -
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
mkdir -p build/experiments
scratch=$(mktemp -d "$repo_root/build/experiments/2220-counter-overflow.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

for pass in first second; do
  fresh="$scratch/$pass"
  native="$fresh/native"
  generated="$fresh/compact"
  mkdir "$fresh"
  printf 'Replay pass: %s\n' "$pass"
  lake env lean tests/CounterAmounts.lean
  lake env lean --run NoctiumMain.lean compile tests/CounterAmounts.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --output "$native"
  "$compactc" --skip-zk tests/compact/CounterAmounts.compact "$generated"
  mkdir -p "$generated/node_modules/@midnight-ntwrk"
  ln -s "$runtime" "$generated/node_modules/@midnight-ntwrk/compact-runtime"
  NOCTIUM_COMPACT_RUNTIME_DIR="$runtime" node tests/compact/counter-amounts.mjs "$generated" > "$fresh/compact.json"
  verify_pins "$fresh/compact.json" "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['selectedNativeSha256']['CounterAmounts.apply.zkir'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$fresh/compact.json" "$native" "$tampered" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed apply relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: CounterAmounts.apply.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed apply relation digest rejected before native tests.'

  NOCTIUM_COUNTER_AMOUNTS_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test counter_amounts nested_increment_overflow_rejects_after_valid_root_increment \
    -- --ignored --exact
  NOCTIUM_COUNTER_AMOUNTS_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test counter_amounts nested_counter_underflow_after_valid_root_decrement_preserves_state \
    -- --ignored --exact
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean nested Counter overflow replay passes completed.'
