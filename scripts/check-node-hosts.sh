#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/node-hosts.XXXXXXXX")
trap 'rm -rf "${work:?}"' EXIT
sdk=sdk/typescript
"$sdk/node_modules/.bin/tsc" -p "$sdk/tsconfig.json"
compile() {
  .lake/build/bin/noctium compile "$1" --output "$work/$2" \
    --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
    --emit ledger --emit witness --emit control --bindings typescript
}
compile contracts/WitnessSource.lean witness
bindings=$work/witness/bindings/typescript
node sdk/typescript/test/transaction-host.mjs "$bindings/TypedWitness.ScalarWitness.claim.ts"
node sdk/typescript/test/pair-host.mjs "$bindings/TypedWitness.PairWitness.claim.ts"
export NOCTIUM_PAIR_CALL_ARGUMENTS_BINDING="$bindings/TypedWitness.PairCallArguments.claim.ts"
node --test sdk/typescript/test/named-result-host.mjs sdk/typescript/test/named-result-recovery.mjs
compile examples/PrivateStateCounter.lean counter
node sdk/typescript/test/counter-host.mjs "$work/counter/bindings/typescript/NoctiumExamples.PrivateStateCounter.advance.ts"
compile contracts/ConstructorPreflight.lean ctor
bash scripts/proofs/build-sdk-inspect-client.sh "$work/ctor" "$work/client"
cp "$sdk/test/generated/inspect-live.mjs" "$work/client/dist/"
node sdk/typescript/test/inspect-live-host.mjs "$work/client/dist/inspect-live.mjs"
