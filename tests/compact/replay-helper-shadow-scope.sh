#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt=${NOCTIUM_REPLAY_RECEIPT:-$repo_root/docs/development/helper-shadow-scope-receipt.json}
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
  python3 - "$1" "$repo_root" "$2" "$3" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
root, compact_output, native = map(Path, sys.argv[2:])
sources = receipt['sourceSha256']
selected = receipt['selectedNativeSha256']
expected_sources = {
    'tests/HelperShadow.lean', 'tests/HelperShadowInvalid.lean',
    'tests/compact/HelperShadow.compact', 'tests/compact/HelperShadowInvalid.compact',
    'tests/compact/helper-shadow.mjs', 'runtime/tests/pure_helpers.rs',
}
expected_selected = {
    f'HelperShadow.{name}.{suffix}'
    for name in ('outer', 'distinct')
    for suffix in ('impact.json', 'zkir')
}
if set(sources) != expected_sources or set(selected) != expected_selected:
    raise SystemExit('receipt pin inventory differs from six inputs and four selected artifacts')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for relative, expected in sources.items():
    check(root / relative, expected)
if compact_output != Path('-'):
    result = receipt['compactResult']
    expected = {
        'compiler': receipt['profile']['compactCompiler'],
        'runtime': receipt['profile']['compactRuntime'],
        'sources': {
            'HelperShadow': sources['tests/compact/HelperShadow.compact'],
            'HelperShadowInvalid': sources['tests/compact/HelperShadowInvalid.compact'],
        },
        'accepted': {'outer': result['outer'], 'distinct': result['distinctLocalName']},
        'rejection': {
            'exitCode': result['shadowedExitCode'],
            'diagnostic': result['shadowedFullDiagnostic'],
            'outputDirectoryAbsent': result['shadowedOutputDirectoryAbsent'],
        },
    }
    try:
        observed = json.loads(compact_output.read_text())
    except (OSError, ValueError) as error:
        raise SystemExit(f'Compact observation unreadable: {error}') from error
    if json.dumps(observed, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise SystemExit('Compact observation mismatch: full JSON differs from compactResult')
if native != Path('-'):
    for relative, expected in selected.items():
        check(native / relative, expected)
PY
}

python3 tests/compact/replay_oracle.py "$receipt"
verify_evidence "$receipt" - -
mkdir -p build/experiments
scratch=$(mktemp -d "$repo_root/build/experiments/2207-helper-shadow.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

built=0
for pass in first second; do
  fresh="$scratch/$pass"
  native="$fresh/native"
  linked="$fresh/linked"
  invalid="$fresh/invalid"
  mkdir "$fresh"
  printf 'Replay pass: %s\n' "$pass"
  node tests/compact/helper-shadow.mjs "$compactc" "$runtime" > "$fresh/compact.json"
  python3 tests/compact/replay_oracle.py "$receipt" "$fresh/compact.json"
  verify_evidence "$receipt" "$fresh/compact.json" -
  if (( built == 0 )); then
    lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
    built=1
  fi
  lake env lean tests/HelperShadow.lean
  lake env lean tests/ReadableLinkedHelpers.lean
  lake env lean --run NoctiumMain.lean compile tests/HelperShadow.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --output "$native"
  if lake env lean --run NoctiumMain.lean compile tests/HelperShadowInvalid.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --output "$invalid" > "$fresh/reject.log" 2>&1; then
    printf '%s\n' 'Hidden helper compiled successfully.' >&2
    exit 1
  fi
  grep -Fq "helper 'measure' is hidden by a value binding" "$fresh/reject.log"
  test ! -e "$invalid"
  lake env lean --run NoctiumMain.lean compile tests/ReadableLinkedHelpers.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$linked"
  verify_evidence "$receipt" - "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['selectedNativeSha256']['HelperShadow.outer.impact.json'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_evidence "$tampered" "$fresh/compact.json" "$native" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed outer plan digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: HelperShadow.outer.impact.json:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed outer plan digest rejected before native tests.'

  cp "$fresh/compact.json" "$native/compact.json"
  NOCTIUM_HELPER_SHADOW_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test pure_helpers helper_shadow_outer_preserves_selected_field_seven_return \
    -- --ignored --exact
  NOCTIUM_READABLE_LINKED_HELPERS_DIR="$linked" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test pure_helpers linked_readable_helpers_preserve_native_argument_order \
    -- --ignored --exact
  rm -rf -- "$fresh"
done
printf '%s\n' 'Two clean helper-shadow replay passes completed.'
