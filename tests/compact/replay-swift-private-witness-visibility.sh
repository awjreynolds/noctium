#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
receipt="$repo_root/docs/development/swift-private-witness-visibility-receipt.json"
compactc=${COMPACTC_0361:-$main_checkout/build/experiments/1647-immediate-merge/compact-bin/compactc}
runtime=${COMPACT_RUNTIME_0210:-$main_checkout/build/experiments/1638/compact/node_modules/@midnight-ntwrk/compact-runtime}
export CARGO_HOME=${CARGO_HOME:-$main_checkout/build/toolchains/cargo}
export RUSTUP_HOME=${RUSTUP_HOME:-$main_checkout/build/toolchains/rustup}
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$main_checkout/runtime/target}
export LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-$main_checkout/.lake/artifact-cache}
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
export PATH="$CARGO_HOME/bin:$PATH"
cd "$repo_root"

[[ $(sw_vers -productVersion) == 26.7.3 ]]
[[ $(uname -m) == arm64 ]]
[[ $(xcodebuild -version | head -1) == 'Xcode 27.2' ]]
[[ $(swift --version | head -1) == *'Swift version 6.4.2'* ]]
[[ $(lake env lean --version) == 'Lean (version 4.35.0,'* ]]
[[ $(cargo +1.100.0 --version) == 'cargo 1.100.0'* ]]
[[ $("$compactc" --version) == '0.36.1 (7fa3a117c'* ]]
[[ $(node -p "require(process.argv[1]).version" "$runtime/package.json") == 0.21.0 ]]

verify_pins() {
  python3 - "$1" "$repo_root" "$2" <<'PY'
import hashlib, json, pathlib, sys
receipt = json.loads(pathlib.Path(sys.argv[1]).read_text())
root, generated = map(pathlib.Path, sys.argv[2:])
assert len(receipt['sourceSha256']) == 10
assert len(receipt['selectedArtifactSha256']) == 5
def check(path, expected):
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f'pin mismatch: {path}: expected {expected}, got {actual}')
for relative, expected in receipt['sourceSha256'].items():
    check(root / relative, expected)
if generated != pathlib.Path('-'):
    for relative, expected in receipt['selectedArtifactSha256'].items():
        check(generated / relative, expected)
PY
}

verify_pins "$receipt" -
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
mkdir -p build/experiments
scratch=$(mktemp -d "$repo_root/build/experiments/2192-swift-visibility.XXXXXX")
trap 'rm -rf "$scratch"' EXIT

for pass in first second; do
  fresh="$scratch/$pass"
  native="$fresh/native"
  mkdir "$fresh"
  printf 'Replay pass: %s\n' "$pass"
  lake env lean tests/WitnessVisibility.lean
  lake env lean --run NoctiumMain.lean compile tests/WitnessVisibility.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$native"
  node tests/compact/witness-visibility.mjs "$compactc" "$runtime" > "$native/compact.json"
  lake env lean -o "$fresh/WitnessVisibility.olean" tests/WitnessVisibility.lean
  lake env env LEAN_PATH="$fresh:$repo_root/.lake/build/lib/lean" \
    lean --run tests/WitnessVisibilityHostControl.lean \
    > "$native/WitnessVisibility.selectedByte.host.control.json"
  verify_pins "$receipt" "$native"

  tampered="$fresh/tampered-receipt.json"
  python3 - "$receipt" "$tampered" <<'PY'
import json, pathlib, sys
receipt = json.loads(pathlib.Path(sys.argv[1]).read_text())
receipt['selectedArtifactSha256']['WitnessVisibility.selectedByte.host.control.json'] = '0' * 64
pathlib.Path(sys.argv[2]).write_text(json.dumps(receipt))
PY
  if verify_pins "$tampered" "$native" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'A changed host-control digest passed before Swift.' >&2
    exit 1
  fi
  grep -Fq 'pin mismatch:' "$fresh/tampered.stderr"
  printf '%s\n' 'Changed host-control digest rejected before Swift.'

  NOCTIUM_WITNESS_VISIBILITY_COMPACT="$native/compact.json" \
    NOCTIUM_WITNESS_VISIBILITY_DIR="$native" \
    cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
      --no-default-features --features zkir-321 --test witness_visibility \
      public_scalar_private_bytes_and_selected_release_match_native_relation -- --ignored --exact
  bash sdk/swift/package.sh "$fresh/package" aarch64-apple-darwin
  mkdir "$fresh/clang-cache" "$fresh/swiftpm-cache"
  CLANG_MODULE_CACHE_PATH="$fresh/clang-cache" \
    SWIFTPM_MODULECACHE_OVERRIDE="$fresh/clang-cache" \
    XDG_CACHE_HOME="$fresh/swiftpm-cache" \
    NOCTIUM_WITNESS_VISIBILITY_DIR="$native" \
    swift test --disable-sandbox --package-path "$fresh/package" \
      --filter WitnessVisibilitySessionTests
  python3 - "$fresh/package/CNoctium.xcframework/macos-arm64/libnoctium_runtime.a" <<'PY'
import hashlib, pathlib, sys
path = pathlib.Path(sys.argv[1])
print(f'fresh archive {path.name} sha256={hashlib.sha256(path.read_bytes()).hexdigest()} bytes={path.stat().st_size}')
PY
  rm -rf "$fresh"
done
printf '%s\n' 'Two clean Swift witness visibility replay passes completed.'
