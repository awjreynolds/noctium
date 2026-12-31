#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
offline=
if [[ ${1:-} == --offline ]]; then
  offline=yes
  shift
fi
record=${1:?Pass the path of the record}
if [[ -e $record ]]; then
  echo "A record exists: $record. Keep or remove it before another run." >&2
  exit 2
fi
# shellcheck source=scripts/noctium-dev-env.sh
source scripts/noctium-dev-env.sh
chrome=${CHROME:-$(command -v google-chrome)}
export CHROME=$chrome
export PATH="$PWD/build/host-tools:$PATH"
export CARGO_BUILD_JOBS=4 RAYON_NUM_THREADS=4
if [[ $(uname -s) == Linux ]]; then
  export CC_wasm32_unknown_unknown=clang-18 AR_wasm32_unknown_unknown=llvm-ar-18
fi
umask 077
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/hosts.XXXXXXXX")
trap 'rm -rf -- "${work:?}"' EXIT
sdk=$PWD/sdk/typescript
tools=$sdk/node_modules/.bin
client=TypedWitness.ScalarWitness.claim
rust=(--locked --manifest-path runtime/Cargo.toml --features localnet)

npm ci --prefix "$sdk" --ignore-scripts --no-audit --no-fund
npm ci --prefix scripts/preview --ignore-scripts --no-audit --no-fund
lake build noctium
node scripts/zkir/bootstrap-native.mjs build/zkir
cargo build "${rust[@]}" --bin noctium-bundle --example browser_localnet_provider --example sdk_scalar_receipt_audit
cargo rustc "${rust[@]}" --lib --crate-type cdylib
cargo test "${rust[@]}" --test typed_witness_localnet --no-run
python3 -B sdk/typescript/test/prepare-qualification.py --measure-manifest \
  --compiler .lake/build/bin/noctium --zkir build/zkir/bin/zkir \
  --bundler "$CARGO_TARGET_DIR/debug/noctium-bundle" --parameters build/verified-params "$work/prepared"
node "$sdk/pack.mjs" "$work/package"

app=$work/app web=$work/app/web fixture=$work/prepared/fixture
mkdir -p "$web"
echo '{"private":true,"type":"module"}' >"$app/package.json"
npm install --offline --ignore-scripts --no-audit --no-fund --cache "$work/cache" --prefix "$app" "$work"/package/*.tgz
.lake/build/bin/noctium compile contracts/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --emit control --bindings typescript --output "$app/compiled"
cp "$app/compiled/bindings/typescript/$client.ts" "$sdk"/test/proof/{app,recover}.ts "$app/"
cp sdk/node/tests/localnet-replay.mjs "$app/native.mjs"
cp scripts/localnet/loaded-package.mjs sdk/node/tests/replay-worker.mjs "$app/"
cp sdk/web/tests/transaction-replay.mjs "$web/"
echo 'await import("./transaction-replay.mjs")' >"$web/witness-smoke.js"
cp sdk/web/tests/{witness-smoke.html,browser-localnet.ts} "$fixture"/web/{srs,client.json} "$web/"
cp "$app"/node_modules/@noctium/sdk/web/noctium_witness* "$web/"
cp -R "$fixture/bundle" "$web/bundle"
manifest=$(shasum -a 256 "$fixture/bundle/manifest.json" | cut -d' ' -f1)
sed -E "s/(trustedManifestSha256: )\"[0-9a-f]{64}\"/\1\"$manifest\"/" \
  "$sdk/test/proof/scalar-fixture.mjs" >"$app/scalar-fixture.mjs"
[[ $(grep -c "trustedManifestSha256: \"$manifest\"" "$app/scalar-fixture.mjs") == 1 ]]
cp "$app/scalar-fixture.mjs" "$web/"
node sdk/typescript/test/value-wire.mjs "$web"
node runtime/web/tests/retained-target.mjs "$web" "$web" "$manifest"
bash scripts/proofs/build-verifier-maintenance-bundles.sh --current "$work/maintenance-bundles"
node runtime/web/tests/staged-target.mjs "$web" "$work/maintenance-bundles"
"$tools/tsc" --strict --exactOptionalPropertyTypes --noUncheckedIndexedAccess --target ES2022 \
  --module ESNext --moduleResolution bundler --noEmit "$app"/*.ts
"$tools/tsc" --strict --target ES2022 --module ES2022 --moduleResolution bundler \
  --lib ES2022,ESNext.Disposable,WebWorker "$web/browser-localnet.ts"
(
  cd "$app"
  "$tools/esbuild" app.ts recover.ts "$client.ts" --bundle --splitting --platform=neutral \
    --format=esm --target=es2022 --outdir=web '--external:./node_modules/@noctium/sdk/*'
  package=node_modules/@noctium/sdk
  mkdir -p "web/$package/web" "web/$package/typescript/dist"
  cp "$package"/typescript/dist/*.js "web/$package/typescript/dist/"
  cp "$package/web/transaction.mjs" "web/$package/web/"
  echo 'export * from "./node_modules/@noctium/sdk/web/transaction.mjs"' >web/transaction.mjs
)
python3 -B scripts/localnet/run-hosts.py "$work" "$record" --chrome "$chrome" ${offline:+--offline}
if [[ $offline ]]; then echo "NOT RUN: the hosts on a local node. Everything they need was built." >&2; fi
