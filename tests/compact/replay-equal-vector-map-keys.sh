#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/equal-vector-map-keys-receipt.json"
compactc=${COMPACTC_0361:-$main_checkout/build/experiments/1647-immediate-merge/compact-bin/compactc}
runtime=${COMPACT_RUNTIME_0210:-$main_checkout/build/experiments/1638/compact/node_modules/@midnight-ntwrk/compact-runtime}
export CARGO_HOME=${CARGO_HOME:-$main_checkout/build/toolchains/cargo}
export RUSTUP_HOME=${RUSTUP_HOME:-$main_checkout/build/toolchains/rustup}
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$main_checkout/runtime/target}
export LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-$main_checkout/.lake/artifact-cache}
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
export PATH="$CARGO_HOME/bin:$PATH"
cd "$repo_root"

[[ $("$compactc" --version) == '0.36.1 (7fa3a117c'* ]]
[[ $(node -p "require(process.argv[1]).version" "$runtime/package.json") == 0.21.0 ]]
[[ $(lake env lean --version) == 'Lean (version 4.35.0,'* ]]
[[ $(cargo +1.100.0 --version) == 'cargo 1.100.0'* ]]

verify_pins() {
  python3 - "$1" "$repo_root" "$2" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
root, generated = map(Path, sys.argv[2:])
source = receipt['sourceSha256']
selected = receipt['selectedNativeSha256']
if len(source) != 5 or len(selected) != 12:
    raise SystemExit('receipt must retain five source and twelve native pins')
names = {f'VectorMapKeys.{name}.{suffix}' for name in
         ('lookup', 'member', 'remove', 'size', 'strictLookup', 'update')
         for suffix in ('impact.json', 'zkir')}
if set(selected) != names:
    raise SystemExit('receipt native pin inventory differs from six plan and relation pairs')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for relative, expected in source.items():
    check(root / relative, expected)
if generated != Path('-'):
    for relative, expected in selected.items():
        check(generated / relative, expected)
PY
}

verify_pins "$receipt" -
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
mkdir -p build/experiments
scratch=$(mktemp -d "$repo_root/build/experiments/2191-equal-vector-map-keys.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

for pass in first second; do
  fresh="$scratch/$pass"
  native="$fresh/native"
  mkdir "$fresh"
  printf 'Replay pass: %s\n' "$pass"
  lake env lean tests/VectorMapKeys.lean
  node tests/compact/vector-map-keys.mjs "$compactc" "$runtime" > "$fresh/compact.json"
  lake env lean --run NoctiumMain.lean compile tests/VectorMapKeys.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$native"
  verify_pins "$receipt" "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['selectedNativeSha256']['VectorMapKeys.strictLookup.zkir'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$native" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed strictLookup relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: VectorMapKeys.strictLookup.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed strictLookup relation digest rejected before native test.'

  NOCTIUM_VECTOR_MAP_KEYS_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test vector_map_keys vector_map_keys_preserve_order_overwrite_and_missing_lookup \
    -- --ignored --exact
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean equal-vector Map replay passes completed.'
