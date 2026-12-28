#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
: "${NOCTIUM_REPLAY_FIXTURE:?Set the absolute ScalarWitness fixture root}"
: "${CHROME:?Set the Chrome executable path}"
mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/browser-proof.XXXXXX")"
trap 'rm -rf "$scratch"' EXIT
web="$scratch/web"
bash sdk/web/package.sh "$web"
npm test --prefix sdk/typescript
.lake/build/bin/noctium compile contracts/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --bindings typescript --output "$scratch/compiled"
mkdir -p "$scratch/node_modules/@noctium"
ln -s "$PWD/sdk/typescript" "$scratch/node_modules/@noctium/sdk"
cp "$scratch/compiled/bindings/typescript/TypedWitness.ScalarWitness.claim.ts" \
  sdk/typescript/test/proof/app.ts sdk/web/proof.d.mts "$scratch/"
sdk/typescript/node_modules/.bin/tsc --strict --exactOptionalPropertyTypes --noUncheckedIndexedAccess \
  --module ESNext --moduleResolution Bundler --target ES2022 --lib ES2022,DOM \
  --outDir "$web" "$scratch"/*.ts "$scratch/proof.d.mts"
cp sdk/web/proof*.mjs sdk/web/tests/proof-replay.mjs sdk/typescript/test/proof/scalar-fixture.mjs "$web/"
cp -R sdk/typescript/dist "$web/sdk"
cp -R "$NOCTIUM_REPLAY_FIXTURE/bundle" "$web/bundle"
cp "$NOCTIUM_REPLAY_FIXTURE/web/srs" "$web/srs"
cp runtime/tests/fixtures/ledger-parameters/development.params "$web/chain.params"
cat > "$web/index.html" <<'HTML'
<!doctype html><meta charset="utf-8">
<script type="importmap">{"imports":{"@noctium/sdk":"./sdk/index.js","@noctium/sdk/transaction-host":"./sdk/transaction-host.js"}}</script>
<script type="module" src="./proof-replay.mjs"></script>
HTML
python3 sdk/web/tests/proof-replay.py "$web" "$CHROME"
