#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/nominal-uint-default-return-receipt.json"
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
    'Noctium/Frontend/Core.lean',
    'tests/NominalUInt.lean',
    'tests/compact/NominalUint.compact',
    'tests/compact/nominal-uint.mjs',
    'runtime/tests/nominal_uint_default_return.rs',
}
artifacts = {
    'NominalUInt.NominalAmountDefault.readDefault.impact.json',
    'NominalUInt.NominalAmountDefault.readDefault.zkir',
}
if set(receipt['sourceSha256']) != sources or set(receipt['selectedNativeSha256']) != artifacts:
    raise SystemExit('receipt pin inventory differs from five sources and two artifacts')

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
lake build Noctium.Frontend Noctium.Cli Noctium.Compiler
mkdir -p build/experiments
scratch=$(mktemp -d "$repo_root/build/experiments/2223-nominal-default.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

for pass in first second; do
  fresh="$scratch/$pass"
  native="$fresh/native"
  mkdir "$fresh"
  printf 'Replay pass: %s\n' "$pass"
  lake env lean tests/NominalUInt.lean
  node tests/compact/nominal-uint.mjs "$compactc" "$runtime"

  cat > "$fresh/BadDefault.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
namespace NominalDefaultMismatch
noctium_uint_type Amount := UInt 8
noctium_uint_type Count := UInt 8
noctium_circuit badDefault where
  private input : Amount
  output result : Count := default(Amount)
end
end NominalDefaultMismatch
LEAN
  if lake env lean --run NoctiumMain.lean compile "$fresh/BadDefault.lean" \
      --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
      --emit ledger --output "$fresh/rejected" > "$fresh/rejected.log" 2>&1; then
    printf '%s\n' 'Amount-to-Count default return unexpectedly compiled.' >&2
    exit 1
  fi
  [[ ! -e $fresh/rejected ]]
  python3 - "$fresh" <<'PY'
from pathlib import Path
import sys
fresh = Path(sys.argv[1])
source = fresh / 'BadDefault.lean'
expected = (f'{source}:8:27: error: nominal UInt values require an explicit cast and must match the target type\n'
            f'{source}:12:0: error: source contains no Noctium circuit declarations\n')
observed = (fresh / 'rejected.log').read_text()
if observed != expected:
    raise SystemExit(f'Amount-to-Count diagnostic changed:\n{observed}')
PY
  printf '%s\n' 'Amount-to-Count default return rejected with exact diagnostic and no output.'

  lake env lean --run NoctiumMain.lean compile tests/NominalUInt.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$native"
  verify_pins "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['selectedNativeSha256']['NominalUInt.NominalAmountDefault.readDefault.zkir'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$native" "$tampered" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed readDefault relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: NominalUInt.NominalAmountDefault.readDefault.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed readDefault relation digest rejected before native test.'

  NOCTIUM_NOMINAL_DEFAULT_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test nominal_uint_default_return nominal_uint_default_return_binds_typed_zero \
    -- --ignored --exact
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean nominal UInt default-return replay passes completed.'
