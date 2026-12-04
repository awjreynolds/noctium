#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/zero-width-set-snapshot-abi-receipt.json"
revision=cba5aa36dd4c1456532a95b74312ca1b5e8648d9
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
  python3 - "$1" "$2" "$3" "$4" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
source, native, compact = map(Path, sys.argv[2:])
if receipt['replay']['revision'] != 'cba5aa36dd4c1456532a95b74312ca1b5e8648d9':
    raise SystemExit('replay revision changed')
source_paths = {
    'lean': 'tests/ZeroWidthSet.lean',
    'compact': 'tests/compact/ZeroWidthSet.compact',
    'compactRunner': 'tests/compact/zero-width-set.mjs',
    'nativeChecker': 'runtime/tests/native_zero_width_set.rs',
}
native_paths = {'noctiumManifest': 'noctium.json'}
for operation in ('readMember', 'addMember', 'deleteMember'):
    native_paths[f'{operation}Plan'] = f'ZeroWidthSet.{operation}.impact.json'
    native_paths[f'{operation}Zkir'] = f'ZeroWidthSet.{operation}.zkir'
if set(receipt['sourceSha256']) != set(source_paths):
    raise SystemExit('source pin inventory differs from four inputs')
if set(receipt['generatedSha256']) != {'compactResult'} | set(native_paths):
    raise SystemExit('generated pin inventory differs from Compact and seven native artifacts')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for key, relative in source_paths.items():
    check(source / relative, receipt['sourceSha256'][key])
if native != Path('-'):
    for key, relative in native_paths.items():
        check(native / relative, receipt['generatedSha256'][key])
if compact != Path('-'):
    check(compact, receipt['generatedSha256']['compactResult'])
    oracle = json.loads(compact.read_text())
    encode = lambda value: json.dumps(value, sort_keys=True, separators=(',', ':'))
    membership = [step['result'][0] for step in oracle['steps']]
    if encode(membership) != encode(receipt['observed']['membership']):
        raise SystemExit('Compact membership mismatch')
    if oracle['compact'] != receipt['toolchains']['compactCompiler']:
        raise SystemExit('Compact compiler identity mismatch')
    if oracle['runtime'] != receipt['toolchains']['compactRuntime']:
        raise SystemExit('Compact runtime identity mismatch')
PY
}

mkdir -p "$repo_root/build/experiments"
scratch=$(mktemp -d "$repo_root/build/experiments/2235-zero-width-set.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

for pass in first second; do
  fresh="$scratch/$pass"
  source="$fresh/source"
  native="$fresh/native"
  mkdir -p "$source"
  git -C "$repo_root" archive "$revision" | tar -xf - -C "$source"
  printf 'Replay pass: %s\n' "$pass"
  verify_pins "$receipt" "$source" - -
  cd "$source"
  [[ $(lake env lean --version) == 'Lean (version 4.35.0,'* ]]
  lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
  lake env lean tests/ZeroWidthSet.lean
  node tests/compact/zero-width-set.mjs "$compactc" "$runtime" > "$fresh/compact.json"
  lake env lean --run NoctiumMain.lean compile tests/ZeroWidthSet.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$native"
  verify_pins "$receipt" "$source" "$native" "$fresh/compact.json"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['generatedSha256']['readMemberZkir'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$source" "$native" "$fresh/compact.json" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed readMember relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: ZeroWidthSet.readMember.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed readMember relation digest rejected before native tests.'

  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['observed']['membership'][0] = 0
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$source" "$native" "$fresh/compact.json" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Numeric membership passed exact JSON verification.' >&2
    exit 1
  fi
  grep -Fq 'Compact membership mismatch' "$fresh/tampered.stderr"
  printf '%s\n' 'Numeric membership rejected before native tests.'

  NOCTIUM_ZERO_WIDTH_SET_DIR="$native" NOCTIUM_ZERO_WIDTH_SET_COMPACT="$fresh/compact.json" \
    cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
      --no-default-features --features zkir-321 --test native_zero_width_set -- --ignored
  cd "$repo_root"
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean zero-width Set C snapshot replay passes completed.'
