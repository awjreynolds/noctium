#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/zero-only-uint-codec-receipt.json"
compactc=${COMPACTC_0361:-$main_checkout/build/experiments/1647-immediate-merge/compact-bin/compactc}
runtime=${COMPACT_RUNTIME_0210:-$main_checkout/build/experiments/1647-immediate-merge/compact-runtime/package}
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
  python3 - "${3:-$receipt}" "$repo_root" "$1" "$2" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

def unique_object(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise SystemExit('Duplicate key in receipt JSON')
    return result

receipt = json.loads(Path(sys.argv[1]).read_text(), object_pairs_hook=unique_object)
root, compact_output, native = map(Path, sys.argv[2:])
sources = {
    'lean': 'tests/ZeroOnlyUintCodec.lean',
    'compact': 'tests/compact/ZeroOnlyUintCodec.compact',
    'profile': 'profiles/midnight-ledger-9-zkir-3.2.1-target.json',
    'compactRunner': 'tests/compact/zero-only-uint-codec.mjs',
    'compactOracle': 'tests/zero-only-uint-codec-evidence.json',
    'nativeTest': 'runtime/tests/zero_only_uint_codec.rs',
}
artifacts = {
    'inspect': 'ZeroOnlyUintCodec.inspect.impact.json',
    'decodePadded': 'ZeroOnlyUintCodec.decodePadded.impact.json',
    'metadata': 'noctium.json',
    'inspectRelation': 'ZeroOnlyUintCodec.inspect.zkir',
    'decodePaddedRelation': 'ZeroOnlyUintCodec.decodePadded.zkir',
}
generated = {'contractInfo': 'compactContractInfoSha256',
             'callableDeclaration': 'compactDeclarationSha256'}
if set(receipt['sourceSha256']) != set(sources) or set(receipt['artifactSha256']) != set(artifacts):
    raise SystemExit('receipt pin inventory differs from six inputs and five artifacts')
if set(receipt['compactGeneratedSha256']) != set(generated):
    raise SystemExit('receipt Compact generated pin inventory differs')

def check(path, expected):
    try:
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise SystemExit(f'pin missing: {path}: {error}') from error
    if observed != expected:
        raise SystemExit(f'pin mismatch: {path.name}: expected {expected}, got {observed}')

for name, relative in sources.items():
    check(root / relative, receipt['sourceSha256'][name])
if compact_output != Path('-'):
    output = compact_output.read_bytes()
    if output != (root / sources['compactOracle']).read_bytes():
        raise SystemExit('Compact output differs from the retained oracle')
    observed = json.loads(output)
    for name, field in generated.items():
        if observed[field] != receipt['compactGeneratedSha256'][name]:
            raise SystemExit(f'Compact generated pin mismatch: {name}')
    expected_result = {
        'exclusiveBound': int(observed['exclusiveBound']),
        **{name: observed[name] for name in (
            'exact', 'exactDecoded', 'padded', 'paddedDecoded',
            'nonzeroTrailingBytes', 'nonzeroTrailingDecoded',
        )},
        'value1': 'typed input rejection',
        'bool': 'typed input rejection',
    }
    if (json.dumps(receipt['result'], sort_keys=True) != json.dumps(expected_result, sort_keys=True)
            or observed['value1Rejected'] is not True or observed['boolRejected'] is not True):
        raise SystemExit('Compact result differs from retained observations')
if native != Path('-'):
    for name, relative in artifacts.items():
        check(native / relative, receipt['artifactSha256'][name])
PY
}

verify_pins - -
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
mkdir -p build/experiments
scratch=$(mktemp -d "$repo_root/build/experiments/2224-zero-only-uint.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

for pass in first second; do
  fresh="$scratch/$pass"
  native="$fresh/native"
  mkdir "$fresh"
  printf 'Replay pass: %s\n' "$pass"
  node tests/compact/zero-only-uint-codec.mjs "$compactc" "$runtime" > "$fresh/compact.json"
  verify_pins "$fresh/compact.json" -
  lake env lean tests/ZeroOnlyUintCodec.lean
  lake env lean examples/ScalarSerialization.lean
  lake env lean tests/ZeroWidthCastControl.lean
  node tests/compact/nominal-scalar-serialization.mjs "$compactc" "$runtime"
  node tests/compact/zero-width-casts.mjs "$compactc" "$runtime"
  lake env lean --run NoctiumMain.lean compile tests/ZeroOnlyUintCodec.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$native"
  verify_pins - "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json
from pathlib import Path
import sys
receipt = json.loads(Path(sys.argv[1]).read_text())
receipt['artifactSha256']['decodePaddedRelation'] = '0' * 64
Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$fresh/compact.json" "$native" "$tampered" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'Changed decodePadded relation digest passed verification.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch: ZeroOnlyUintCodec.decodePadded.zkir:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed decodePadded relation digest rejected before native test.'

  NOCTIUM_ZERO_ONLY_UINT_CODEC_DIR="$native" cargo +1.100.0 test --locked --offline \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --test zero_only_uint_codec zero_only_uint_exact_and_padded_wire_match_compact \
    -- --ignored --exact
  rm -rf -- "$fresh"
done
python3 scripts/check-compact-capability-register.py
python3 scripts/check-branding.py
printf '%s\n' 'Two clean zero-only Uint codec replay passes completed.'
