#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
receipt=${1:-$repo_root/docs/development/p256-maybe-identity-receipt.json}
[[ -f $receipt ]] || { printf 'Receipt missing: %s\n' "$receipt" >&2; exit 2; }
receipt=$(cd -- "$(dirname -- "$receipt")" && pwd)/$(basename -- "$receipt")
shared_root=$(git -C "$repo_root" rev-parse --path-format=absolute --git-common-dir)
shared_root=$(cd -- "$shared_root/.." && pwd)
revision=74079c192e33274492350901a30595dbd1f90ff8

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
  python3 - "$receipt" "$1" "$2" "$3" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
source, oracle, native = map(Path, sys.argv[2:])
if receipt['replay'] != {
    'sourceRevision': '74079c192e33274492350901a30595dbd1f90ff8',
    'launcher': 'tests/compact/replay-p256-maybe-identity.sh',
}:
    raise SystemExit('replay revision or launcher differs from the pinned original')
sources = {
    'lean': 'tests/P256MaybeIdentity.lean',
    'compact': 'tests/compact/P256MaybeIdentity.compact',
    'compactOracle': 'tests/compact/p256-maybe-identity.mjs',
    'pinnedControl': 'tests/compact/maybe-bytes-curves.mjs',
    'nativeTest': 'runtime/tests/p256_maybe_identity.rs',
}
modules = {'Cli', 'Compiler', 'Frontend'}
artifacts = {
    'plan': 'P256MaybeIdentity.inspect.impact.json',
    'circuit': 'P256MaybeIdentity.inspect.zkir',
    'witnessControl': 'P256MaybeIdentity.inspect.witness.control.json',
    'metadata': 'noctium.json',
}
if set(receipt['sourceSha256']) != set(sources):
    raise SystemExit('source pin inventory differs from the five recorded inputs')
if set(receipt['compilerModulesSha256']) != modules:
    raise SystemExit('Lean module pin inventory differs from the three recorded modules')
if set(receipt['artifactSha256']) != set(artifacts):
    raise SystemExit('artifact pin inventory differs from the four recorded outputs')

def check(path, expected):
    try:
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if actual != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {actual}')

for name, relative in sources.items():
    check(source / relative, receipt['sourceSha256'][name])
if oracle != Path('-') or native != Path('-'):
    for name in sorted(modules):
        check(source / f'.lake/build/lib/lean/Noctium/{name}.olean',
              receipt['compilerModulesSha256'][name])
if oracle != Path('-'):
    check(oracle, receipt['compactOracleOutputSha256'])
    output = json.loads(oracle.read_text())
    expected = {
        'fixture': 'P256MaybeIdentity.inspect',
        'compact': receipt['toolchain']['compactCompiler'],
        'runtime': receipt['toolchain']['compactRuntime'],
        'generator': receipt['generator'],
        'presentGenerator': receipt['someGenerator'],
        'presentIdentity': receipt['someIdentity'],
        'absentIdentity': receipt['noneIdentity'],
        'identityPoint': receipt['identity'],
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
  scratch=$(mktemp -d "$shared_root/build/experiments/2252-p256-maybe-$pass.XXXXXXXX")
  scratch_dirs+=("$scratch")
  source="$scratch/source"
  mkdir "$source"
  git -C "$repo_root" archive "$revision" | tar -x -C "$source"
  printf 'Replay pass: %s\n' "$pass"
  verify_pins "$source" - -
  cd "$source"
  lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
  node tests/compact/maybe-bytes-curves.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210"
  node tests/compact/p256-maybe-identity.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" \
    > "$scratch/oracle.json"
  verify_pins "$source" "$scratch/oracle.json" -
  lake env lean tests/P256MaybeIdentity.lean
  lake env lean --run NoctiumMain.lean compile tests/P256MaybeIdentity.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$scratch/native"
  verify_pins "$source" "$scratch/oracle.json" "$scratch/native"

  tampered="$scratch/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['artifactSha256']['witnessControl'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  original_receipt=$receipt
  receipt=$tampered
  if verify_pins "$source" "$scratch/oracle.json" "$scratch/native" \
      > "$scratch/tampered.stdout" 2> "$scratch/tampered.stderr"; then
    printf 'Changed witness-control digest passed verification.\n' >&2
    exit 1
  fi
  receipt=$original_receipt
  grep -Fq 'pin mismatch: P256MaybeIdentity.inspect.witness.control.json:' "$scratch/tampered.stderr"
  printf 'Changed witness-control digest rejected before native test.\n'

  NOCTIUM_P256_MAYBE_DIR="$scratch/native" NOCTIUM_P256_MAYBE_ORACLE="$scratch/oracle.json" \
    cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
      --no-default-features --features zkir-321 --test p256_maybe_identity \
      some_identity_and_none_keep_distinct_bound_tags -- --ignored --exact
  cd "$repo_root"
  rm -rf -- "$scratch"
  scratch_dirs=()
done
printf 'Two clean P-256 Maybe identity replay passes completed.\n'
