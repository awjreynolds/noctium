#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
receipt=${1:-$repo_root/docs/development/swift-selected-record-assertion-receipt.json}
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
[[ $(swift --version | head -1) == *'Apple Swift version 6.4.2 '* ]]
[[ $(xcodebuild -version) == $'Xcode 27.2\nBuild version 27B52' ]]
if ! command -v cargo >/dev/null 2>&1; then
  export CARGO_HOME=${CARGO_HOME:-$shared_root/build/toolchains/cargo}
  export RUSTUP_HOME=${RUSTUP_HOME:-$shared_root/build/toolchains/rustup}
  export PATH="$CARGO_HOME/bin:$PATH"
fi
[[ $(cargo +1.100.0 --version) == 'cargo 1.100.0'* ]]
[[ $(rustc +1.100.0 --version) == 'rustc 1.100.0'* ]]
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$shared_root/runtime/target}
export CARGO_NET_OFFLINE=true
export LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-$shared_root/.lake/artifact-cache}
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
cd "$repo_root"

verify_pins() {
  python3 - "$receipt" "$repo_root" "$1" "$2" "$3" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
root, observation, control, package = map(Path, sys.argv[2:])
if receipt['verifiedReplay']['launcher'] != 'tests/compact/replay-swift-selected-record-assertion.sh':
    raise SystemExit('replay launcher differs from the recorded path')
sources = {
    'leanSource': 'tests/SelectedRecordAssertion.lean',
    'hostControl': 'sdk/swift/Tests/NoctiumTests/Fixtures/SelectedRecordAssertion/compareHost.control.json',
    'compactSource': 'tests/compact/SelectedRecordAssertion.compact',
    'compactComparator': 'tests/compact/selected-record-assertion.mjs',
    'swiftTest': 'sdk/swift/Tests/NoctiumTests/SelectedRecordAssertionTests.swift',
}
recorded = set(sources) | {'sourceObservation', 'packagedStaticLibrary'}
if set(receipt['sha256']) != recorded:
    raise SystemExit('receipt pin inventory differs from five inputs and two host outputs')

def check(path, expected):
    try:
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if actual != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {actual}')

for name, relative in sources.items():
    check(root / relative, receipt['sha256'][name])
if observation != Path('-'):
    check(observation, receipt['sha256']['sourceObservation'])
if control != Path('-'):
    check(control, receipt['sha256']['hostControl'])
    if control.read_bytes() != (root / sources['hostControl']).read_bytes():
        raise SystemExit('emitted host Control differs from packaged fixture')
if package != Path('-'):
    fixture = package / 'Tests/NoctiumTests/Fixtures/SelectedRecordAssertion/compareHost.control.json'
    swift_test = package / 'Tests/NoctiumTests/SelectedRecordAssertionTests.swift'
    check(fixture, receipt['sha256']['hostControl'])
    check(swift_test, receipt['sha256']['swiftTest'])
PY
}

verify_pins - - -
mkdir -p "$shared_root/build/experiments"
scratch_dirs=()
cleanup() { for directory in "${scratch_dirs[@]}"; do rm -rf -- "$directory"; done; }
trap cleanup EXIT

for pass in first second; do
  scratch=$(mktemp -d "$shared_root/build/experiments/2249-selected-record-$pass.XXXXXXXX")
  scratch_dirs+=("$scratch")
  printf 'Replay pass: %s\n' "$pass"
  verify_pins - - -
  lake build Noctium.Frontend Noctium.Cli Noctium.Compiler
  lake env lean --run NoctiumMain.lean compile tests/SelectedRecordAssertion.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit observations --output "$scratch/observations"
  observation="$scratch/observations/SelectedRecordAssertion.compare.observations.json"
  verify_pins "$observation" - -
  lake env lean -o "$scratch/SelectedRecordAssertion.olean" tests/SelectedRecordAssertion.lean
  lake env lean tests/ReadableIteration.lean
  cat > "$scratch/HostPlan.lean" <<'LEAN'
import SelectedRecordAssertion

open Lean Noctium

private def diagnostics (observation : Json) : Except String (List (SourceSpan × String)) := do
  let rows ← (← observation.getObjVal? "assertionDiagnostics").getArr?
  rows.toList.mapM fun row => do
    let span ← row.getObjVal? "span"
    let file ← span.getObjValAs? String "file"
    let line ← span.getObjValAs? Nat "line"
    let column ← span.getObjValAs? Nat "column"
    let message ← row.getObjValAs? String "message"
    pure (({file, line, column} : SourceSpan), message)

def main (args : List String) : IO Unit := do
  let [observationPath] := args | throw (IO.userError "pass the emitted observation JSON")
  let observation ← IO.FS.readFile observationPath
  let diagnostics ← IO.ofExcept (Json.parse observation >>= diagnostics)
  let program := SelectedRecordAssertion.compare.__program
  match Control.compileTypedWithLimits {} program
      "noctium.witness-circuit.SelectedRecordAssertion.compare.v1" 1048576 diagnostics with
  | .ok plan => IO.println plan.pretty
  | .error diagnostic => throw (IO.userError diagnostic.message)
LEAN
  control="$scratch/compareHost.control.json"
  lake env env LEAN_PATH="$scratch:$repo_root/.lake/build/lib/lean" lean --run \
    "$scratch/HostPlan.lean" "$observation" > "$control"
  verify_pins "$observation" "$control" -
  jq -e '.mode == "host" and .binding == null and ([.. | objects | select(.tag? == "assert") | .message] == ["left record denied", "right record denied"])' "$control" > /dev/null
  node tests/compact/selected-record-assertion.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" \
    > "$scratch/compact.json"
  python3 - "$scratch/compact.json" <<'PY'
import json
from pathlib import Path
import sys
output = json.loads(Path(sys.argv[1]).read_text())
expected = {
    'compiler': '0.36.1 (7fa3a117c 2026-11-11)',
    'runtime': '0.21.0',
    'accepted': ['left returns 7, only left effect', 'right returns 9, only right effect'],
    'rejected': ['selected left assertion', 'selected right assertion'],
}
if json.dumps(output, sort_keys=True) != json.dumps(expected, sort_keys=True):
    raise SystemExit('Compact output differs from the type-sensitive recorded comparison')
PY

  tampered="$scratch/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['sha256']['sourceObservation'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  original_receipt=$receipt
  receipt=$tampered
  if verify_pins "$observation" "$control" - \
      > "$scratch/tampered.stdout" 2> "$scratch/tampered.stderr"; then
    printf 'Changed observation digest passed verification.\n' >&2
    exit 1
  fi
  receipt=$original_receipt
  grep -Fq 'pin mismatch: SelectedRecordAssertion.compare.observations.json:' "$scratch/tampered.stderr"
  printf 'Changed observation digest rejected before Swift test.\n'

  export CLANG_MODULE_CACHE_PATH="$scratch/clang-cache"
  export SWIFTPM_MODULECACHE_OVERRIDE="$scratch/swift-cache"
  export XDG_CACHE_HOME="$scratch/cache"
  bash sdk/swift/package.sh "$scratch/package" aarch64-apple-darwin
  verify_pins "$observation" "$control" "$scratch/package"
  package_library=$(find "$scratch/package" -name libnoctium_runtime.a -type f -print)
  [[ -n $package_library && $(printf '%s\n' "$package_library" | wc -l | tr -d ' ') == 1 ]]
  package_sha=$(shasum -a 256 "$package_library" | cut -d ' ' -f 1)
  printf 'Packaged library SHA-256 %s; historical SHA-256 %s\n' \
    "$package_sha" \
    "$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["sha256"]["packagedStaticLibrary"])' "$receipt")"
  swift test --disable-sandbox --package-path "$scratch/package" --filter SelectedRecordAssertionTests
  rm -rf -- "$scratch"
  scratch_dirs=()
done
printf 'Two clean packaged Swift record assertion replay passes completed.\n'
