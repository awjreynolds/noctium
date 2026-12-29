#!/usr/bin/env bash
# Shared build stage. The caller owns a private temporary directory and the Lean environment.
set -euo pipefail
work=${1:?Pass the absolute private work directory}
shift
[[ "$work" == /* && -d "$work" && $# -le 1 ]] || exit 2
web="$work/web"
sdk="$PWD/sdk/typescript"
fixture=${NOCTIUM_REPLAY_FIXTURE:?Set the absolute ScalarWitness fixture directory}
npm test --prefix sdk/node
cargo +1.100.0 rustc --locked --manifest-path runtime/Cargo.toml --lib \
  --features localnet --crate-type cdylib
cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml \
  --features localnet --example browser_localnet_provider --example sdk_scalar_receipt_audit
if [[ $# -eq 1 ]]; then
  cp "$1" "$work/sdk.tgz"
else
  node "$sdk/pack.mjs" "$work"
fi
tarball=("$work"/*.tgz)
test "${#tarball[@]}" = 1
echo '{"private":true,"type":"module"}' > "$work/package.json"
npm install --offline --ignore-scripts --no-audit --no-fund --cache "$work/cache" --prefix "$work" "${tarball[0]}"
package="$work/node_modules/@noctium/sdk"
mkdir "$web"
cp "$package"/web/noctium_witness* "$web/"
# Check the archive and join its executable binding to the reviewed source
# before importing the SDK or bundling the browser adapter.
python3 -B "$sdk/test/check-replay-package.py" "$work" "${tarball[0]}"
shasum -a 256 "${tarball[0]}" "$package"/node/noctium_node.node "$web/noctium_witness_bg.wasm"
.lake/build/bin/noctium compile contracts/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --emit control --bindings typescript --output "$work/compiled"
bash scripts/proofs/check-sdk-inventory.sh "$work" "$work/compiled"
node sdk/typescript/test/check-operation.mjs "$work" "$fixture/bundle"
python3 -B sdk/typescript/test/check-replay-evidence.py "$work/operation.json"
cp "$work/compiled/bindings/typescript/TypedWitness.ScalarWitness.claim.ts" \
  "$sdk/test/proof/recover.ts" "$sdk/test/proof/app.ts" "$work/"
shasum -a 256 "$work"/*.ts
cp sdk/node/tests/localnet-replay.mjs "$work/native.mjs"
cp sdk/node/tests/replay-worker.mjs "$work/"
cp "$fixture/web/srs" "$fixture/web/client.json" sdk/web/tests/{witness-smoke.html,browser-localnet.ts} "$web/"
cp sdk/web/tests/transaction-replay.mjs "$web/witness-smoke.js"
cp "$sdk/test/proof/scalar-fixture.mjs" "$work/"
cp "$work/scalar-fixture.mjs" "$web/"
# Keep esbuild's module comments independent of the random workspace name.
(
  cd "$work"
  "$sdk/node_modules/.bin/esbuild" node_modules/@noctium/sdk/web/transaction.mjs \
    --bundle --format=esm --platform=browser --outfile=web/transaction.mjs
)
# Serve only files listed by the pinned public manifest.
node --input-type=module - "$fixture" "$web" <<'JS'
import {createHash} from "node:crypto"
import {readFileSync, writeFileSync, mkdirSync, copyFileSync} from "node:fs"
import {join, dirname} from "node:path"
import {scalarFixture} from "./sdk/typescript/test/proof/scalar-fixture.mjs"
const [fixture, web] = process.argv.slice(2)
const manifest = readFileSync(join(fixture, "bundle/manifest.json"))
if (createHash("sha256").update(manifest).digest("hex") !== scalarFixture.trustedManifestSha256)
  throw Error("incorrect ScalarWitness manifest")
for (const {path} of JSON.parse(manifest).entries) {
  const output = join(web, "bundle", path)
  mkdirSync(dirname(output), {recursive: true})
  copyFileSync(join(fixture, "bundle", path), output)
}
writeFileSync(join(web, "bundle/manifest.json"), manifest)
JS
node runtime/web/tests/retained-target.mjs "$web" "$web"
"$sdk/node_modules/.bin/tsc" --strict --target ES2022 --module ES2022 --moduleResolution bundler \
  --lib ES2022,ESNext.Disposable,WebWorker "$web/browser-localnet.ts"
"$sdk/node_modules/.bin/tsc" --strict --exactOptionalPropertyTypes --noUncheckedIndexedAccess \
  --target ES2022 --module ESNext --moduleResolution bundler --noEmit "$work"/*.ts
node "$sdk/test/transaction-host.mjs" "$work/TypedWitness.ScalarWitness.claim.ts"
node "$sdk/test/scalar-host-inputs.mjs" "$work/TypedWitness.ScalarWitness.claim.ts"
node "$sdk/test/shared-client.mjs" "$work"
(
  cd "$work"
  node --input-type=module <<'JS'
import assert from "node:assert/strict"
import {writeFileSync} from "node:fs"
import {protocolVersions} from "@noctium/sdk"
import {scalarFixture} from "./scalar-fixture.mjs"
const versions = {...protocolVersions, hostContextVersion: scalarFixture.hostContext.protocolVersion}
assert.deepEqual(versions, {sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2, hostContextVersion: 1})
writeFileSync("protocols.json", JSON.stringify(versions), {flag: "wx"})
JS
)
