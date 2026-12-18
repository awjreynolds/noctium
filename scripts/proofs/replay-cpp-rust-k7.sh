#!/usr/bin/env bash
# Offline macOS ARM64 comparison of the public C++ and Rust ScalarWitness APIs.
set -euo pipefail

if [[ $# -lt 2 || $# -gt 3 || ! $2 =~ ^[0-9a-f]{64}$ ]]; then
  echo "usage: $0 DYLIB TRUSTED_DYLIB_SHA256 [K7_WEB_DIRECTORY]" >&2
  exit 2
fi
if [[ $(uname -s) != Darwin || $(uname -m) != arm64 ]]; then
  echo 'The C++ replay requires macOS ARM64 with Xcode and APFS.' >&2
  exit 2
fi

library="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
fixture=${3:+$(cd "$3" && pwd)}
cd "$(dirname "$0")/../.."
# shellcheck source=/dev/null
source scripts/noctium-dev-env.sh
fixture=${fixture:-$NOCTIUM_CHECKOUT/build/experiments/1657-k7/web}
export NOCTIUM_WITNESS_PUBLIC_BUNDLE="$fixture/bundle"
export NOCTIUM_WITNESS_PUBLIC_PARAMETERS="$fixture/srs"
export NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256=700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc
export NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256=e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d

check_digest() {
  local actual
  actual=$(shasum -a 256 < "$1")
  if [[ ${actual%% *} != "$2" ]]; then
    echo "SHA-256 mismatch for $1" >&2
    exit 1
  fi
}
check_digest "$NOCTIUM_WITNESS_PUBLIC_BUNDLE/manifest.json" "$NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256"
check_digest "$NOCTIUM_WITNESS_PUBLIC_PARAMETERS" "$NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256"
check_digest "$NOCTIUM_WITNESS_PUBLIC_BUNDLE/profile/target.json" \
  02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093

mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/cpp-rust-k7.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/sdk/lib" "$scratch/sdk/include" "$scratch/target/debug"
staged="$scratch/sdk/lib/libnoctium_runtime.dylib"
cp "$library" "$staged"
check_digest "$staged" "$2"
cp runtime/include/*.h "$scratch/sdk/include/"

# Change only the linker's text stub. Keep the staged Mach-O bytes identical
# to the reviewed library, even when its install name points into a build tree.
xcrun tapi stubify --filetype=tbd-v4 "$staged" -o "$scratch/original.tbd"
sed 's#^install-name:.*#install-name: "@rpath/libnoctium_runtime.dylib"#' \
  "$scratch/original.tbd" > "$scratch/runtime.tbd"
export NOCTIUM_WITNESS_PUBLIC_CPP="$scratch/witness_public_cpp_smoke"
clang++ -std=c++17 -Wall -Wextra -Werror -I "$scratch/sdk/include" \
  runtime/tests/witness_public_cpp_smoke.cpp "$scratch/runtime.tbd" \
  -Wl,-rpath,@loader_path/sdk/lib -o "$NOCTIUM_WITNESS_PUBLIC_CPP"
otool -L "$NOCTIUM_WITNESS_PUBLIC_CPP" | grep -F '@rpath/libnoctium_runtime.dylib ('

# Clone cached dependencies copy-on-write. Cargo writes only to the private
# target and the public Rust verifier requires the native 3.2.1 profile.
if [[ -d "$CARGO_TARGET_DIR/debug/build" ]]; then
  cp -cR "$CARGO_TARGET_DIR/debug/build" "$scratch/target/debug/"
fi
export CARGO_TARGET_DIR="$scratch/target" CARGO_NET_OFFLINE=true RUSTUP_AUTO_INSTALL=0
unset CARGO_BUILD_BUILD_DIR DYLD_LIBRARY_PATH DYLD_FALLBACK_LIBRARY_PATH DYLD_INSERT_LIBRARIES
selector=packaged_cpp_and_rust_verify_the_same_scalar_witness_statement
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test witness_execution_public \
  "$selector" -- --ignored --exact --nocapture | tee "$scratch/result.log"
grep -Fxq "test $selector ... ok" "$scratch/result.log"
printf 'Verified zkir-321 K7 with runtime SHA-256 %s and manifest SHA-256 %s\n' \
  "$2" "$NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256"
