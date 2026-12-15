#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
receipt=${1:-$repo_root/docs/development/nested-either-cpp-control-receipt.json}
[[ -f $receipt ]] || { printf 'Receipt missing: %s\n' "$receipt" >&2; exit 2; }
receipt=$(cd -- "$(dirname -- "$receipt")" && pwd)/$(basename -- "$receipt")
shared_root=$(git -C "$repo_root" rev-parse --path-format=absolute --git-common-dir)
shared_root=$(cd -- "$shared_root/.." && pwd)

: "${COMPACTC_0361:?Set COMPACTC_0361 to the pinned Compact compiler}"
: "${COMPACT_RUNTIME_0210:?Set COMPACT_RUNTIME_0210 to the pinned Compact Runtime package}"
[[ $COMPACTC_0361 == /* && $COMPACT_RUNTIME_0210 == /* ]] || {
  printf 'Compact tool paths must be absolute.\n' >&2
  exit 2
}
[[ $("$COMPACTC_0361" --version) == '0.36.1 (7fa3a117c 2026-11-11)' ]]
[[ $(node -p 'require(process.argv[1]).version' "$COMPACT_RUNTIME_0210/package.json") == 0.21.0 ]]
[[ $(lake env lean --version) == 'Lean (version 4.35.0,'* ]]
[[ $(/usr/bin/clang++ --version | head -1) == 'Apple clang version 21.0.0 (clang-2100.4.1.1)' ]]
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
cd "$repo_root"

verify_pins() {
  python3 - "$receipt" "$repo_root" "$1" "$2" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
root, control, compact = map(Path, sys.argv[2:])
if receipt['replay']['launcher'] != 'tests/compact/replay-nested-either-cpp-control.sh':
    raise SystemExit('replay launcher differs from the recorded path')
sources = {
    'leanSource': 'tests/NestedEitherReturn.lean',
    'controlEmitter': 'tests/NestedEitherCppControl.lean',
    'compactSource': 'tests/compact/NestedEitherReturn.compact',
    'compactRunner': 'tests/compact/nested-either-return.mjs',
    'cppTest': 'runtime/tests/nested_either_control_cpp.cpp',
    'publicHeader': 'runtime/include/noctium_control.h',
}
recorded = set(sources) | {'hostControl', 'compactOutput', 'linkedLibrary'}
if set(receipt['sha256']) != recorded:
    raise SystemExit('receipt pin inventory differs from six sources and three outputs')

def check(path, expected):
    try:
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if actual != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {actual}')

for name, relative in sources.items():
    check(root / relative, receipt['sha256'][name])
if control != Path('-'):
    check(control, receipt['sha256']['hostControl'])
if compact != Path('-'):
    check(compact, receipt['sha256']['compactOutput'])
    output = json.loads(compact.read_text())
    expected = {
        'fixture': 'NestedEitherReturn',
        'compiler': receipt['toolchains']['compactCompiler'],
        'runtime': receipt['toolchains']['compactRuntime'],
        'cases': ['left None', 'left Some(255)', 'right Bytes4 [1,2,3,4]'],
        'inactiveDefaults': 'zero',
        'malformedUint8AndBytes4Rejected': True,
    }
    if json.dumps(output, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise SystemExit('Compact output differs from the type-sensitive recorded oracle')
PY
}

verify_pins - -
mkdir -p "$shared_root/build/experiments"
scratch_dirs=()
cleanup() { for directory in "${scratch_dirs[@]}"; do rm -rf -- "$directory"; done; }
trap cleanup EXIT

for pass in first second; do
  scratch=$(mktemp -d "$shared_root/build/experiments/2250-nested-either-$pass.XXXXXXXX")
  scratch_dirs+=("$scratch")
  printf 'Replay pass: %s\n' "$pass"
  verify_pins - -
  lake build Noctium.Frontend
  lake env lean -o "$scratch/NestedEitherReturn.olean" tests/NestedEitherReturn.lean
  lake env env LEAN_PATH="$scratch:$repo_root/.lake/build/lib/lean" lean --run \
    tests/NestedEitherCppControl.lean > "$scratch/NestedEitherReturn.choose.host.control.json"
  node tests/compact/nested-either-return.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" \
    > "$scratch/compact.json"
  verify_pins "$scratch/NestedEitherReturn.choose.host.control.json" "$scratch/compact.json"

  tampered="$scratch/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['sha256']['hostControl'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  original_receipt=$receipt
  receipt=$tampered
  if verify_pins "$scratch/NestedEitherReturn.choose.host.control.json" "$scratch/compact.json" \
      > "$scratch/tampered.stdout" 2> "$scratch/tampered.stderr"; then
    printf 'Changed host-Control digest passed verification.\n' >&2
    exit 1
  fi
  receipt=$original_receipt
  grep -Fq 'pin mismatch: NestedEitherReturn.choose.host.control.json:' "$scratch/tampered.stderr"
  printf 'Changed host-Control digest rejected before C++ control.\n'

  cargo +1.100.0 rustc --locked --offline --manifest-path runtime/Cargo.toml \
    --lib --no-default-features --features zkir-321 --crate-type cdylib
  library="$CARGO_TARGET_DIR/debug/libnoctium_runtime.dylib"
  [[ -f $library ]]
  library_sha=$(shasum -a 256 "$library" | cut -d ' ' -f 1)
  /usr/bin/clang++ -std=c++17 -Wall -Wextra -Werror \
    runtime/tests/nested_either_control_cpp.cpp -Iruntime/include \
    -L"$CARGO_TARGET_DIR/debug" -lnoctium_runtime \
    -Wl,-rpath,"$CARGO_TARGET_DIR/debug" -o "$scratch/nested-either-cpp"
  actual_library=$(otool -L "$scratch/nested-either-cpp" | \
    awk '$1 ~ /libnoctium_runtime[.]dylib$/ {print $1; exit}')
  [[ $actual_library == /* && -f $actual_library ]]
  actual_sha=$(shasum -a 256 "$actual_library" | cut -d ' ' -f 1)
  [[ $actual_sha == "$library_sha" ]]
  printf 'Linked library: %s SHA-256 %s; historical SHA-256 %s\n' \
    "$actual_library" "$actual_sha" \
    "$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["sha256"]["linkedLibrary"])' "$receipt")"
  "$scratch/nested-either-cpp" "$scratch/NestedEitherReturn.choose.host.control.json"
  rm -rf -- "$scratch"
  scratch_dirs=()
done
printf 'Two clean nested Either C++ control replay passes completed.\n'
