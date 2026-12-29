#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
: "${NOCTIUM_REPLAY_FIXTURE:?Set the absolute ScalarWitness fixture directory}"
: "${NOCTIUM_RUNTIME:?Set the absolute path to the native library}"
: "${CHROME:?Set the Chrome executable path}"
mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/sdk-install.XXXXXX")"
trap 'rm -rf "$scratch"' EXIT
sdk="$PWD/sdk/typescript"
if [[ $# == 0 ]]; then
  node "$sdk/pack.mjs" "$scratch"
  tarball=("$scratch"/*.tgz)
else
  tarball=("$1")
fi
test "${#tarball[@]}" -eq 1 && test -f "${tarball[0]}" || exit 1
package="$(cd "$(dirname "${tarball[0]}")" && pwd)/$(basename "${tarball[0]}")"
.lake/build/bin/noctium compile contracts/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --bindings typescript --output "$scratch/compiled"
for host in node browser; do
  dir="$scratch/$host"
  mkdir "$dir"
  echo '{"private":true,"type":"module"}' > "$dir/package.json"
  npm install --prefix "$dir" --offline --ignore-scripts --no-audit --no-fund --cache "$scratch/cache" "$package"
  cp "$scratch/compiled/bindings/typescript/TypedWitness.ScalarWitness.claim.ts" \
    "$sdk/test/proof/app.ts" "$sdk/test/proof/scalar-fixture.mjs" "$sdk/test/installed/consumer.ts" \
    "$sdk/test/installed/call-host.ts" "$sdk/test/installed/$host.mjs" "$dir/"
  if [[ "$host" == node ]]; then
    cp "$sdk/test/installed/value-wire.ts" "$dir/"
    opts=(--module NodeNext --lib ES2022)
  else
    cp "$sdk/test/installed/browser-value-wire.ts" "$dir/"
    opts=(--module ESNext --moduleResolution Bundler --customConditions browser --lib "ES2022,DOM,ESNext.Disposable")
  fi
  "$sdk/node_modules/.bin/tsc" --strict --exactOptionalPropertyTypes --noUncheckedIndexedAccess \
    --target ES2022 "${opts[@]}" "$dir"/*.ts
done
node "$scratch/node/value-wire.js"
cp "$sdk/test/"{recovery-read-epoch,recovery-dispatch}.test.mjs "$scratch/node/"
node --test "$scratch/node/"{recovery-read-epoch,recovery-dispatch}.test.mjs
node "$sdk/test/installed/verify.mjs" "$scratch" "$package" "$NOCTIUM_REPLAY_FIXTURE"
node "$scratch/node/node.mjs"
web="$scratch/public"
for mode in normal broken; do
  if [[ "$mode" == broken ]]; then
    printf 'incompatible wasm' > "$web/noctium_witness_bg.wasm"
  fi
  printf '<!doctype html><html data-mode="%s"><script type="module" src="./main.js"></script></html>' "$mode" > "$web/index.html"
  python3 sdk/web/tests/proof-replay.py "$web" "$CHROME" "--installed-$mode"
done
