#!/usr/bin/env bash
set -euo pipefail

if [[ $# -lt 2 || $# -gt 3 || ! $2 =~ ^[0-9a-f]{64}$ ]]; then
  echo "usage: $0 DYLIB TRUSTED_DYLIB_SHA256 [SCALAR_WITNESS_FIXTURE]" >&2
  echo "Prepare the fixture with sdk/typescript/test/prepare-qualification.py. The default is" >&2
  echo "build/experiments/scalar-witness/fixture in the main checkout." >&2
  exit 2
fi
if [[ $(uname -s) != Darwin || $(uname -m) != arm64 ]]; then
  echo 'The C++ replay requires macOS ARM64 with Xcode and APFS.' >&2
  exit 2
fi

library="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
prepared=${3:+$(cd "$3" && pwd)}
cd "$(dirname "$0")/../.."
# shellcheck source=/dev/null
source scripts/noctium-dev-env.sh
prepared=${prepared:-$NOCTIUM_CHECKOUT/build/experiments/scalar-witness/fixture}

mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/cpp-rust-k7.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/sdk/lib" "$scratch/sdk/include" "$scratch/target/debug"

digest() {
  local line
  line=$(shasum -a 256 < "$1")
  echo "${line%% *}"
}
python3 -B scripts/proofs/stage_scalar_fixture.py "$prepared" "$scratch/fixture"
export NOCTIUM_WITNESS_PUBLIC_BUNDLE="$scratch/fixture/bundle"
export NOCTIUM_WITNESS_PUBLIC_PARAMETERS="$scratch/fixture/srs"
NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256=$(digest "$NOCTIUM_WITNESS_PUBLIC_BUNDLE/manifest.json")
NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256=$(digest "$NOCTIUM_WITNESS_PUBLIC_PARAMETERS")
export NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256 NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256

staged="$scratch/sdk/lib/libnoctium_runtime.dylib"
cp "$library" "$staged"
if [[ $(digest "$staged") != "$2" ]]; then
  echo "SHA-256 mismatch for $library" >&2
  exit 1
fi
cp runtime/include/*.h "$scratch/sdk/include/"

xcrun tapi stubify --filetype=tbd-v4 "$staged" -o "$scratch/original.tbd"
sed 's#^install-name:.*#install-name: "@rpath/libnoctium_runtime.dylib"#' \
  "$scratch/original.tbd" > "$scratch/runtime.tbd"
export NOCTIUM_WITNESS_PUBLIC_CPP="$scratch/witness_public_cpp_smoke"
clang++ -std=c++17 -Wall -Wextra -Werror -I "$scratch/sdk/include" \
  runtime/tests/witness_public_cpp_smoke.cpp "$scratch/runtime.tbd" \
  -Wl,-rpath,@loader_path/sdk/lib -o "$NOCTIUM_WITNESS_PUBLIC_CPP"
otool -L "$NOCTIUM_WITNESS_PUBLIC_CPP" | grep -F '@rpath/libnoctium_runtime.dylib ('

if [[ -d "$CARGO_TARGET_DIR/debug/build" ]]; then
  cp -cR "$CARGO_TARGET_DIR/debug/build" "$scratch/target/debug/"
fi
export CARGO_TARGET_DIR="$scratch/target" CARGO_NET_OFFLINE=true RUSTUP_AUTO_INSTALL=0
unset CARGO_BUILD_BUILD_DIR DYLD_LIBRARY_PATH DYLD_FALLBACK_LIBRARY_PATH DYLD_INSERT_LIBRARIES
selector=packaged_cpp_and_rust_verify_the_same_scalar_witness_statement
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --test witness_execution_public \
  "$selector" -- --ignored --exact --nocapture | tee "$scratch/result.log"
grep -Fxq "test $selector ... ok" "$scratch/result.log"
printf 'Verified the K9 scalar witness with runtime SHA-256 %s and manifest SHA-256 %s\n' \
  "$2" "$NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256"
