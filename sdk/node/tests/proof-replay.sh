#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
: "${NOCTIUM_REPLAY_FIXTURE:?Set the absolute ScalarWitness fixture root}"
: "${NOCTIUM_RUNTIME:?Set the absolute ZKIR 4.0.0-rc.2 runtime library path}"
mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/node-proof.XXXXXX")"
trap 'rm -rf "$scratch"' EXIT
npm test --prefix sdk/typescript
npm test --prefix sdk/node
.lake/build/bin/noctium compile contracts/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --bindings typescript --output "$scratch/compiled"
mkdir -p "$scratch/node_modules/@noctium"
ln -s "$PWD/sdk/typescript" "$scratch/node_modules/@noctium/sdk"
echo '{"type":"module"}' > "$scratch/package.json"
cp "$scratch/compiled/bindings/typescript/TypedWitness.ScalarWitness.claim.ts" \
  sdk/typescript/test/proof/app.ts "$scratch/"
sdk/typescript/node_modules/.bin/tsc --strict --exactOptionalPropertyTypes --noUncheckedIndexedAccess \
  --target ES2022 --lib ES2022 --module NodeNext "$scratch"/*.ts sdk/node/proof.d.mts
bash sdk/node/build.sh "$scratch/noctium_node.node"
node sdk/node/tests/proof-replay.mjs "$scratch" --scratch-addon
