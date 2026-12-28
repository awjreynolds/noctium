#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$(pwd -P)
[[ $# -eq 0 || ($# -eq 1 && $1 == --rehearsal) || ($# -eq 2 && $1 == --parameter-terms && -f $2) ]] || {
  echo "usage: scripts/release/release.sh [--rehearsal | --parameter-terms FILE]" >&2
  exit 2
}
[[ $(uname -sm) == "Darwin arm64" ]] || {
  echo "This command builds for macOS arm64 only." >&2
  exit 1
}
[[ -z $(git status --porcelain) ]] || {
  echo "Commit or remove these changes first:" >&2
  git status --short >&2
  exit 1
}
for path in build/noctium-macos-arm64 build/release; do
  [[ ! -e $path ]] || {
    echo "$path already exists" >&2
    exit 1
  }
done
# shellcheck source=scripts/noctium-dev-env.sh
source scripts/noctium-dev-env.sh
missing=()
for tool in cargo rustc lean lake node jq python3; do
  command -v "$tool" >/dev/null || missing+=("$tool")
done
((${#missing[@]} == 0)) || {
  echo "Missing tools: ${missing[*]}" >&2
  exit 1
}
[[ $(node --version) == v24.* ]] || {
  echo "Expected Node 24, found $(node --version)" >&2
  exit 1
}

cache=$NOCTIUM_CHECKOUT/build
export CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
cargo +1.100.0 fetch --locked --manifest-path runtime/Cargo.toml
python3 -B scripts/proving_parameters.py --fetch "$cache/verified-params"
[[ -f $cache/zkir/build-manifest.json ]] || node scripts/zkir/bootstrap-native.mjs "$cache/zkir"

separator=$'\x1f'
target=$CARGO_TARGET_DIR
CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$root=/noctium${separator}--remap-path-prefix=$target=/target${separator}--remap-path-prefix=$CARGO_HOME=/cargo"
CFLAGS="-ffile-prefix-map=$target=/target -ffile-prefix-map=$CARGO_HOME=/cargo"
export CARGO_ENCODED_RUSTFLAGS CFLAGS CXXFLAGS=$CFLAGS
scripts/release/build-local.sh
unset CARGO_ENCODED_RUSTFLAGS CFLAGS CXXFLAGS
python3 -B scripts/release/archive.py pack build/noctium-macos-arm64 build/release "$@"
