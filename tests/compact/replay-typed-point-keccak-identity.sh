#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/typed-point-keccak-identity-receipt.json"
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
[[ $(lake env lean --version) == 'Lean (version 4.35.0,'* ]]

verify_pins() {
  python3 - "$receipt" "$1" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
root = Path.cwd()
native = Path(sys.argv[2])
sources = receipt['sourceSha256']
selected = receipt['selectedArtifactSha256']
expected_sources = {
    'tests/TypedPointKeccak.lean',
    'tests/compact/TypedPointKeccak.compact',
    'tests/compact/typed-point-keccak.mjs',
    'runtime/tests/typed_point_keccak.rs',
}
expected_selected = {
    'TypedPointKeccak.hash.impact.json',
    'TypedPointKeccak.hash.zkir',
}
if set(sources) != expected_sources or set(selected) != expected_selected:
    raise SystemExit('receipt pin inventory differs from four sources and two artifacts')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for relative, expected in sources.items():
    check(root / relative, expected)
if native != Path('-'):
    for relative, expected in selected.items():
        check(native / relative, expected)
PY
}

mkdir -p "$repo_root/build/experiments"
scratch=$(mktemp -d "$repo_root/build/experiments/2236-typed-point-keccak.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
for pass in first second; do
  fresh="$scratch/$pass"
  native="$fresh/native"
  mkdir -p "$fresh"
  printf 'Replay pass: %s\n' "$pass"
  verify_pins -
  lake env lean tests/TypedPointKeccak.lean
  node tests/compact/typed-point-keccak.mjs "$compactc" "$runtime" > "$fresh/compact.txt"
  [[ $(cat "$fresh/compact.txt") == 'Compact 0.36.1 (7fa3a117c 2026-11-11) / runtime 0.21.0: generator and identity typed Keccak digests match' ]]
  lake env lean --run NoctiumMain.lean compile tests/TypedPointKeccak.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$native"
  verify_pins "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['selectedArtifactSha256']['TypedPointKeccak.hash.zkir'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  original_receipt=$receipt
  receipt=$tampered
  if verify_pins "$native" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed hash relation digest passed verification.' >&2
    exit 1
  fi
  receipt=$original_receipt
  grep -Fq 'pin mismatch: TypedPointKeccak.hash.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed hash relation digest rejected before native test.'

  NOCTIUM_TYPED_POINT_KECCAK_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test typed_point_keccak typed_secp256k1_identity_and_generator_match_fresh_relation \
    -- --ignored --exact
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean typed point Keccak replay passes completed.'
