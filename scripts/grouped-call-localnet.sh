#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
exec cargo test --locked --manifest-path runtime/Cargo.toml --features localnet --test native_composition -- --ignored --exact grouped_call::grouped_payment_finalizes_and_refuses_changed_receipts
