#!/usr/bin/env bash
# Run the host callback plan for PublicAddressProvider through the public C interface.
set -euo pipefail
cd "$(dirname "$0")/.."

target=${CARGO_TARGET_DIR:-$PWD/runtime/target}
scratch=$(mktemp -d)
trap 'rm -r -- "$scratch"' EXIT

lake build Noctium.Frontend Noctium.Compiler
lake env lean -o "$scratch/PublicAddressProvider.olean" tests/PublicAddressProvider.lean
# shellcheck disable=SC2016 # The inner shell expands its own arguments.
lake env sh -c 'LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}" lean --run tests/PublicAddressControlSource.lean' \
  sh "$scratch" >"$scratch/control.json"
cargo +1.100.0 rustc --locked --manifest-path runtime/Cargo.toml \
  --lib --crate-type staticlib
clang -std=c11 -Wall -Wextra -Werror runtime/tests/public_address_control_smoke.c \
  "$target/debug/libnoctium_runtime.a" -framework Security -framework CoreFoundation \
  -framework SystemConfiguration -liconv -lc++ -o "$scratch/smoke"
"$scratch/smoke" "$scratch/control.json"
