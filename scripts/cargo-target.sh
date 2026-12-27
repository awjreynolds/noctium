#!/usr/bin/env bash
# Choose the Cargo target for one checkout: source scripts/cargo-target.sh CHECKOUT
#
# Cargo gives a crate the same name in every checkout and compares only file
# times. In a shared target it silently reuses the programs of another checkout.
# A caller can still name a target in CARGO_TARGET_DIR. NOCTIUM_DEFAULT_CARGO_TARGET
# tells that choice from a default that another checkout set in the same shell.
# Keep the same rule in scripts/cargo_target.py.

if [[ -z ${CARGO_TARGET_DIR:-} || $CARGO_TARGET_DIR == "${NOCTIUM_DEFAULT_CARGO_TARGET:-}" ]]; then
  export NOCTIUM_DEFAULT_CARGO_TARGET="$1/runtime/target"
  export CARGO_TARGET_DIR="$NOCTIUM_DEFAULT_CARGO_TARGET"
fi
