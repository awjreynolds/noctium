#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
if [[ ${CI:-} != true || $(uname -sm) != "Linux x86_64" ]]; then
  echo "This script installs packages. It runs only on a hosted Linux machine." >&2
  exit 2
fi
version=0.2.130
name=wasm-bindgen-$version-x86_64-unknown-linux-musl
digest=9687f3bb551b9f66f37ed32a40d7913a00f7962db653054e56857bc306c3227f
tools=$PWD/build/host-tools
mkdir -p "$tools"
curl --proto '=https' --fail --location --retry 3 --silent --show-error --output "$tools/$name.tar.gz" \
  "https://github.com/wasm-bindgen/wasm-bindgen/releases/download/$version/$name.tar.gz"
echo "$digest  $tools/$name.tar.gz" | sha256sum --check
tar -xzf "$tools/$name.tar.gz" -C "$tools" --strip-components 1 "$name/wasm-bindgen"
[[ $("$tools/wasm-bindgen" --version) == "wasm-bindgen $version" ]]
if ! command -v clang-18 || ! command -v llvm-ar-18; then
  sudo apt-get update -q
  sudo apt-get install -q -y --no-install-recommends clang-18 llvm-18
fi
rustup target add --toolchain "$RUSTUP_TOOLCHAIN" wasm32-unknown-unknown
google-chrome --version
