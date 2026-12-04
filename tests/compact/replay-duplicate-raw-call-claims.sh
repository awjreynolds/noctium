#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt=${NOCTIUM_REPLAY_RECEIPT:-$repo_root/docs/development/duplicate-raw-call-claims-receipt.json}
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

verify_evidence() {
  python3 - "$1" "$repo_root" "$2" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
root, native = map(Path, sys.argv[2:])
inputs = {
    'leanSource': 'tests/NativeCallClaims.lean',
    'compactSource': 'tests/compact/DuplicateRawCallClaims.compact',
    'compactComparator': 'tests/compact/duplicate-raw-call-claims.mjs',
    'nativeTest': 'runtime/tests/duplicate_raw_call_claims.rs',
}
outputs = {
    'nativePlan': 'NativeCallClaims.duplicate.impact.json',
    'nativeRelation': 'NativeCallClaims.duplicate.zkir',
    'nativeMetadata': 'noctium.json',
}
if set(receipt['sha256']) != set(inputs) | set(outputs):
    raise SystemExit('receipt pin inventory differs from four inputs and three artifacts')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for name, relative in inputs.items():
    check(root / relative, receipt['sha256'][name])
if native != Path('-'):
    for name, relative in outputs.items():
        check(native / relative, receipt['sha256'][name])
PY
}

python3 tests/compact/replay_oracle.py "$receipt"
verify_evidence "$receipt" -
mkdir -p build/experiments
scratch=$(mktemp -d "$repo_root/build/experiments/2209-duplicate-raw-claims.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

built=0
for pass in first second; do
  fresh="$scratch/$pass"
  native="$fresh/native"
  mkdir "$fresh"
  printf 'Replay pass: %s\n' "$pass"
  node tests/compact/duplicate-raw-call-claims.mjs "$compactc" "$runtime" > "$fresh/oracle.json"
  python3 tests/compact/replay_oracle.py "$receipt" "$fresh/oracle.json"
  if ! jq -es --slurpfile expected "$receipt" \
    'length == 1 and .[0] == $expected[0].oracle' "$fresh/oracle.json" > /dev/null; then
    printf '%s\n' 'Compact oracle mismatch: expected one JSON value matching receipt /oracle.' >&2
    exit 1
  fi
  if (( built == 0 )); then
    lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
    built=1
  fi
  lake env lean tests/NativeCallClaims.lean
  lake env lean --run NoctiumMain.lean compile tests/NativeCallClaims.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$native"
  verify_evidence "$receipt" "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['sha256']['nativeRelation'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_evidence "$tampered" "$native" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed duplicate relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: NativeCallClaims.duplicate.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed duplicate relation digest rejected before native test.'

  NOCTIUM_DUPLICATE_RAW_CLAIMS_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test duplicate_raw_call_claims identical_raw_claim_payloads_keep_distinct_sequences \
    -- --ignored --exact
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean duplicate raw-call claim replay passes completed.'
