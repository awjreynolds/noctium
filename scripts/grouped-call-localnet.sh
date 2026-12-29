#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
case "${1:?name results or arguments}" in
  results) test=grouped_payment_finalizes_and_refuses_changed_receipts ;;
  arguments) test=grouped_order_finalizes_and_refuses_changed_fields ;;
  *)
    echo "name results or arguments" >&2
    exit 2
    ;;
esac
exec cargo test --locked --manifest-path runtime/Cargo.toml --features localnet --test native_composition -- --ignored --exact "grouped_call::$test"
