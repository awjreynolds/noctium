#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
archive_revision=5e16123fbe9c4117ec02d9aa180c767986d5e3e9
receipt="$repo_root/docs/development/jubjub-schnorr-1020-receipt.json"
compactc=${COMPACTC_0361:-$main_checkout/build/experiments/1647-immediate-merge/compact-bin/compactc}
runtime=${COMPACT_RUNTIME_0210:-$main_checkout/build/experiments/1638/compact/node_modules/@midnight-ntwrk/compact-runtime}
rust_bin=${RUST_TOOLCHAIN_BIN:-$main_checkout/build/toolchains/rustup/toolchains/1.100.0-aarch64-apple-darwin/bin}
export PATH="$rust_bin:$PATH"
export RUSTC="$rust_bin/rustc"
export CARGO_HOME=${CARGO_HOME:-$main_checkout/build/toolchains/cargo}
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$main_checkout/runtime/target}
export LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-$main_checkout/.lake/artifact-cache}
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
cargo=${CARGO:-$rust_bin/cargo}

git -C "$repo_root" cat-file -e "$archive_revision^{commit}"
[[ $("$compactc" --version) == '0.36.1 (7fa3a117c'* ]]
[[ $("$cargo" --version) == 'cargo 1.100.0'* ]]
[[ $("$RUSTC" --version) == 'rustc 1.100.0'* ]]
[[ $(node -p "require(process.argv[1]).version" "$runtime/package.json") == 0.21.0 ]]
[[ -d "$CARGO_HOME" && -d "$CARGO_TARGET_DIR" && -d "$LAKE_CACHE_DIR" ]]

verify_pins() {
  python3 - "$receipt" "$1" "$2" <<'PY'
import hashlib, json, pathlib, sys
receipt = json.loads(pathlib.Path(sys.argv[1]).read_text())
root, native = map(pathlib.Path, sys.argv[2:])
sources = {
    'lean': 'tests/JubjubSchnorr1020.lean',
    'compact': 'tests/compact/JubjubSchnorr1020.compact',
    'compactRunner': 'tests/compact/jubjub-schnorr-1020.mjs',
    'compactOracle': 'tests/fixtures/jubjub-schnorr-1020-reference.json',
    'nativeTest': 'runtime/tests/jubjub_schnorr_1020.rs',
    'pinnedReadableControl': 'tests/compact/readable-signatures.mjs',
}
modules = {
    'frontend': 'Noctium/Frontend.lean',
    'cryptoSignatures': 'Noctium/Crypto/Signatures.lean',
    'compiler': 'Noctium/Compiler.lean',
    'targetProfile': 'profiles/midnight-ledger-9-zkir-3.2.1-target.json',
}
artifacts = {
    'plan': 'JubjubSchnorr1020.verify.impact.json',
    'circuit': 'JubjubSchnorr1020.verify.zkir',
    'metadata': 'noctium.json',
}
def check(path, expected):
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f'pin mismatch: {path}: expected {expected}, got {actual}')
for name, path in sources.items():
    check(root / path, receipt['sourceSha256'][name])
for name, path in modules.items():
    # The retained compiler moved after the original comparison. The archive's
    # own digest is recorded separately from the untouched historical pin.
    expected = receipt['replay']['archiveCompilerModulesSha256'].get(name,
        receipt['compilerModulesSha256'][name])
    check(root / path, expected)
if native != pathlib.Path('-'):
    for name, path in artifacts.items():
        check(native / path, receipt['artifactSha256'][name])
PY
}

mkdir -p "$repo_root/build/experiments"
scratch=$(mktemp -d "$repo_root/build/experiments/2195-jubjub-schnorr-replay.XXXXXX")
trap 'rm -rf "$scratch"' EXIT

for pass in first second; do
  root="$scratch/$pass"
  mkdir "$root"
  git -C "$repo_root" archive "$archive_revision" | tar -x -C "$root"
  verify_pins "$root" -
  printf 'Replay pass: %s\n' "$pass"
  (
    cd "$root"
    [[ $(lake env lean --version) == 'Lean (version 4.35.0,'* ]]
    lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
    lake env lean tests/JubjubSchnorr1020.lean
    mkdir -p build/experiments/1784-jubjub-schnorr-1020
    python3 - <<'PY'
from pathlib import Path
source = Path('tests/JubjubSchnorr1020.lean').read_text()
declaration = '  output valid : Bool := disclose(jubjubSchnorrVerify('
tail = 'message1019], announcement, response, key))'
assert source.count(declaration) == source.count(tail) == 1
source = source.replace(declaration, '  private message1020 : Native\n' + declaration)
source = source.replace(tail, 'message1019, message1020], announcement, response, key))')
Path('build/experiments/1784-jubjub-schnorr-1020/JubjubSchnorr1021.lean').write_text(source)
PY
    python3 - "$receipt" <<'PY'
import hashlib, json, pathlib, sys
receipt = json.loads(pathlib.Path(sys.argv[1]).read_text())
source = pathlib.Path('build/experiments/1784-jubjub-schnorr-1020/JubjubSchnorr1021.lean')
assert hashlib.sha256(source.read_bytes()).hexdigest() == receipt['sourceSha256']['noctium1021Generated']
PY
    if lake env lean build/experiments/1784-jubjub-schnorr-1020/JubjubSchnorr1021.lean \
      > build/experiments/1784-jubjub-schnorr-1020/rejection.log 2>&1; then
      printf '%s\n' '1021-field Lean source was accepted.' >&2
      exit 1
    fi
    rg -Fq 'jubjubSchnorrVerify challenge input exceeds 1024 Native fields' \
      build/experiments/1784-jubjub-schnorr-1020/rejection.log
    [[ ! -e build/experiments/1784-jubjub-schnorr-1020/JubjubSchnorr1021.olean ]]
    if lake env lean --run NoctiumMain.lean compile \
      build/experiments/1784-jubjub-schnorr-1020/JubjubSchnorr1021.lean \
      --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
      --emit ledger --emit witness \
      --output build/experiments/1784-jubjub-schnorr-1020/rejected-native \
      > build/experiments/1784-jubjub-schnorr-1020/rejected-native.log 2>&1; then
      printf '%s\n' '1021-field native compile was accepted.' >&2
      exit 1
    fi
    rg -Fq 'jubjubSchnorrVerify challenge input exceeds 1024 Native fields' \
      build/experiments/1784-jubjub-schnorr-1020/rejected-native.log
    [[ ! -e build/experiments/1784-jubjub-schnorr-1020/rejected-native ]]
    node tests/compact/jubjub-schnorr-1020.mjs "$compactc" "$runtime" \
      > build/experiments/1784-jubjub-schnorr-1020/compact-oracle.json
    cmp tests/fixtures/jubjub-schnorr-1020-reference.json \
      build/experiments/1784-jubjub-schnorr-1020/compact-oracle.json
    node tests/compact/readable-signatures.mjs "$compactc" "$runtime" \
      > build/experiments/1784-jubjub-schnorr-1020/readable-control.json
    lake env lean --run NoctiumMain.lean compile tests/JubjubSchnorr1020.lean \
      --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
      --emit ledger --emit witness \
      --output build/experiments/1784-jubjub-schnorr-1020/native
  )
  native="$root/build/experiments/1784-jubjub-schnorr-1020/native"
  verify_pins "$root" "$native"
  python3 - "$receipt" "$root" <<'PY'
import hashlib, json, pathlib, sys
r = json.loads(pathlib.Path(sys.argv[1]).read_text())
root = pathlib.Path(sys.argv[2]) / 'build/experiments/1784-jubjub-schnorr-1020'
for key, path in [('pinnedReadableControlOutputSha256', root / 'readable-control.json')]:
    assert hashlib.sha256(path.read_bytes()).hexdigest() == r[key]
PY
  tampered="$root/build/experiments/1784-jubjub-schnorr-1020/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json, pathlib, sys
r = json.loads(pathlib.Path(sys.argv[1]).read_text())
r['artifactSha256']['circuit'] = '0' * 64
pathlib.Path(sys.argv[2]).write_text(json.dumps(r))
PY
  if receipt="$tampered" verify_pins "$root" "$native" \
    > "$root/tampered.stdout" 2> "$root/tampered.stderr"; then
    printf '%s\n' 'Tampered circuit digest passed.' >&2
    exit 1
  fi
  rg -Fq 'pin mismatch:' "$root/tampered.stderr"
  printf '%s\n' 'Tampered circuit digest rejected before native test.'
  NOCTIUM_SCHNORR_1020_DIR="$root/build/experiments/1784-jubjub-schnorr-1020" \
    "$cargo" test --manifest-path "$root/runtime/Cargo.toml" --locked --offline \
      --no-default-features --features zkir-321 --test jubjub_schnorr_1020 \
      jubjub_schnorr_1020_matches_compact_and_binds_result -- --ignored --exact
  rm -rf "$root"
done
printf '%s\n' 'Two clean Jubjub Schnorr replay passes completed.'
