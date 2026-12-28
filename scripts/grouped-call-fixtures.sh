#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-write}
fixtures=runtime/tests/fixtures/grouped-call
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
mkdir -p build/experiments "$fixtures"
scratch=$(mktemp -d "$PWD/build/experiments/grouped-call.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
for example in GroupedCallArguments:OrderVault.forward:OrderTarget.pay \
  GroupedCallResults:PaymentVault.forward:PaymentTarget.pay; do
  IFS=: read -r source caller callee <<<"$example"
  lake env .lake/build/bin/noctium compile "tests/$source.lean" \
    --target "$profile" --emit ledger --output "$scratch/$source"
  mkdir -p "$fixtures/$source"
  for file in noctium.json {"$caller","$callee"}.{impact.json,zkir}; do
    case $mode in
      write) cp "$scratch/$source/$file" "$fixtures/$source/$file" ;;
      --check) cmp "$scratch/$source/$file" "$fixtures/$source/$file" ;;
      *)
        echo "use no argument or --check" >&2
        exit 2
        ;;
    esac
  done
done
