#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

output=${1:?pass a new output directory}
mkdir -p "$output"
if ! cargo +1.100.0 rustc --locked --manifest-path runtime/Cargo.toml --features localnet \
  --lib --crate-type staticlib -- --print native-static-libs \
  >"$output/build.log" 2>&1; then
  cat "$output/build.log" >&2
  exit 1
fi
read -ra libraries < <(sed -n 's/.*native-static-libs: //p' "$output/build.log")
"${CXX:-c++}" -std=c++17 -Wall -Wextra -Werror -I runtime/include \
  runtime/tests/native_composition/cpp_owner.cpp \
  "${CARGO_TARGET_DIR:-$PWD/runtime/target}/debug/libnoctium_runtime.a" \
  "${libraries[@]}" -o "$output/host"
