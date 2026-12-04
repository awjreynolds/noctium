#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
receipt=${1:-$repo_root/docs/development/p256-wire-roles-receipt.json}
[[ -f $receipt ]] || { printf 'Receipt missing: %s\n' "$receipt" >&2; exit 2; }
receipt=$(cd -- "$(dirname -- "$receipt")" && pwd)/$(basename -- "$receipt")
shared_root=$(git -C "$repo_root" rev-parse --path-format=absolute --git-common-dir)
shared_root=$(cd -- "$shared_root/.." && pwd)
revision=3477132ef9fcd50e27f8320ee2d78da70de0201f

: "${COMPACTC_0361:?Set COMPACTC_0361 to the pinned Compact compiler}"
: "${COMPACT_RUNTIME_0210:?Set COMPACT_RUNTIME_0210 to the pinned Compact Runtime package}"
[[ $COMPACTC_0361 == /* && $COMPACT_RUNTIME_0210 == /* ]] || {
  printf 'Compact tool paths must be absolute.\n' >&2
  exit 2
}
[[ $("$COMPACTC_0361" --version) == '0.36.1 (7fa3a117c 2026-11-11)' ]]
[[ $(node -p 'require(process.argv[1]).version' "$COMPACT_RUNTIME_0210/package.json") == 0.21.0 ]]
[[ $(lake env lean --version) == 'Lean (version 4.35.0,'* ]]
if ! command -v cargo >/dev/null 2>&1; then
  export CARGO_HOME=${CARGO_HOME:-$shared_root/build/toolchains/cargo}
  export RUSTUP_HOME=${RUSTUP_HOME:-$shared_root/build/toolchains/rustup}
  export PATH="$CARGO_HOME/bin:$PATH"
fi
[[ $(cargo +1.100.0 --version) == 'cargo 1.100.0'* ]]
[[ $(rustc +1.100.0 --version) == 'rustc 1.100.0'* ]]
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$shared_root/runtime/target}
export LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-$shared_root/.lake/artifact-cache}
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
git -C "$repo_root" cat-file -e "$revision^{commit}"

verify_pins() {
  python3 - "$receipt" "$1" "$2" "$3" "$4" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
source, short, compact, native = map(Path, sys.argv[2:])
if receipt['replay'] != {
    'sourceRevision': '3477132ef9fcd50e27f8320ee2d78da70de0201f',
    'launcher': 'tests/compact/replay-p256-wire-roles.sh',
}:
    raise SystemExit('replay revision or launcher differs from the pinned original')
sources = {
    'lean': 'tests/P256WireRoles.lean',
    'compact': 'tests/compact/P256WireRoles.compact',
    'compactOracle': 'tests/compact/p256-wire-roles.mjs',
    'nativeTest': 'runtime/tests/p256_wire_roles.rs',
}
modules = {'Cli', 'Compiler', 'Frontend'}
artifacts = {
    'plan': 'P256WireRoles.roundTrip.impact.json',
    'circuit': 'P256WireRoles.roundTrip.zkir',
    'metadata': 'noctium.json',
}
if set(receipt['sourceSha256']) != set(sources) | {'negativeLean'}:
    raise SystemExit('source pin inventory differs from the five recorded inputs')
if set(receipt['compilerModulesSha256']) != modules:
    raise SystemExit('Lean module pin inventory differs from the three recorded modules')
if set(receipt['artifactSha256']) != set(artifacts):
    raise SystemExit('artifact pin inventory differs from the three recorded outputs')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for name, relative in sources.items():
    check(source / relative, receipt['sourceSha256'][name])
check(short, receipt['sourceSha256']['negativeLean'])
if compact != Path('-') or native != Path('-'):
    for name in sorted(modules):
        check(source / f'.lake/build/lib/lean/Noctium/{name}.olean',
              receipt['compilerModulesSha256'][name])
if compact != Path('-'):
    check(compact, receipt['compactOracleOutputSha256'])
    output = json.loads(compact.read_text())
    expected = {
        'fixture': 'P256WireRoles',
        'compact': receipt['toolchain']['compactCompiler'],
        'runtime': receipt['toolchain']['compactRuntime'],
        'baseModulus': receipt['baseModulus'],
        'scalarModulus': receipt['scalarModulus'],
        'cases': receipt['cases'],
        'rejectedInputWidth': receipt['rejectedInputWidth'],
        'rejectedScalarSerializeWidth': receipt['rejectedScalarSerializeWidth'],
        'stateUnchanged': True,
    }
    if json.dumps(output, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise SystemExit('Compact output differs from the type-sensitive recorded observations')
if native != Path('-'):
    for name, relative in artifacts.items():
        check(native / relative, receipt['artifactSha256'][name])
PY
}

mkdir -p "$shared_root/build/experiments"
scratch_dirs=()
cleanup() { for directory in "${scratch_dirs[@]}"; do rm -rf -- "$directory"; done; }
trap cleanup EXIT

for pass in first second; do
  scratch=$(mktemp -d "$shared_root/build/experiments/2253-p256-$pass.XXXXXXXX")
  scratch_dirs+=("$scratch")
  source="$scratch/source"
  mkdir "$source"
  git -C "$repo_root" archive "$revision" | tar -x -C "$source"
  short="$scratch/ShortScalar.lean"
  python3 - "$source/tests/P256WireRoles.lean" "$short" <<'PY'
from pathlib import Path
import sys
text = Path(sys.argv[1]).read_text()
text = text.replace('serialize(scalar, 33)', 'serialize(scalar, 31)')
text = text.replace('Bytes 33', 'Bytes 31')
text = text[:text.index('private def p256WireRolesEntry')]
Path(sys.argv[2]).write_text(text)
PY
  printf 'Replay pass: %s\n' "$pass"
  verify_pins "$source" "$short" - -
  cd "$source"
  lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
  verify_pins "$source" "$short" - -
  node tests/compact/p256-wire-roles.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" > "$scratch/compact.json"
  verify_pins "$source" "$short" "$scratch/compact.json" -
  lake env lean tests/P256WireRoles.lean
  if lake env lean --run NoctiumMain.lean compile "$short" \
      --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
      --emit ledger --output "$scratch/rejected" > "$scratch/short.log" 2>&1; then
    printf 'Lean accepted width-31 Scalar serialization.\n' >&2
    exit 1
  fi
  lean_diagnostic=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["leanWidth31Diagnostic"])' "$receipt")
  grep -Fq "$lean_diagnostic" "$scratch/short.log"
  [[ ! -e $scratch/rejected ]]
  lake env lean --run NoctiumMain.lean compile tests/P256WireRoles.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --output "$scratch/native"
  verify_pins "$source" "$short" "$scratch/compact.json" "$scratch/native"

  tampered="$scratch/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['artifactSha256']['circuit'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  original_receipt=$receipt
  receipt=$tampered
  if verify_pins "$source" "$short" "$scratch/compact.json" "$scratch/native" \
      > "$scratch/tampered.stdout" 2> "$scratch/tampered.stderr"; then
    printf 'Changed circuit digest passed verification.\n' >&2
    exit 1
  fi
  receipt=$original_receipt
  grep -Fq 'pin mismatch: P256WireRoles.roundTrip.zkir:' "$scratch/tampered.stderr"
  printf 'Changed circuit digest rejected before native test.\n'

  NOCTIUM_P256_WIRE_ROLES_DIR="$scratch/native" \
  NOCTIUM_P256_WIRE_ROLES_COMPACT="$scratch/compact.json" \
    cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
      --no-default-features --features zkir-321 --test p256_wire_roles \
      p256_wire_roles_reduce_at_scalar_modulus_and_bind_outputs -- --ignored --exact
  cd "$repo_root"
  rm -rf -- "$scratch"
  scratch_dirs=()
done
printf 'Two clean P-256 wire-role replay passes completed.\n'
