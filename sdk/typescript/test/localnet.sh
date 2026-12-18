#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
source scripts/noctium-dev-env.sh
: "${NOCTIUM_REPLAY_FIXTURE:?Set the absolute K7 fixture directory}"
: "${NOCTIUM_REPLAY_PARAMETERS:?Set the absolute Ledger 9 funding parameter directory}"
: "${CHROME:?Set the path to Chrome}"
mkdir -p build/experiments
work="$(mktemp -d "$PWD/build/experiments/sdk-localnet.XXXXXX")"
trap 'rm -rf "$work"' EXIT
web="$work/web"
sdk="$PWD/sdk/typescript"
fixture="$NOCTIUM_REPLAY_FIXTURE"
export NOCTIUM_SDK_BOUNDARY_REPORT="$work/sdk-boundaries.json"
bash scripts/proofs/replay-sdk-boundaries.sh > "$NOCTIUM_SDK_BOUNDARY_REPORT"
NOCTIUM_PAIR_WITNESS_PROOF_SRS="$fixture/web/srs" bash scripts/proofs/replay-sdk-scalar.sh "$work/scalar-profile"
npm test --prefix sdk/node
cargo +1.100.0 rustc --locked --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features localnet,zkir-321 --crate-type cdylib
cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features localnet,zkir-321 --example browser_localnet_provider --example sdk_scalar_receipt_audit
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
# Check installed files before importing the SDK or bundling the browser adapter.
python3 -B - "$work" "${tarball[0]}" <<'PYTHON'
import sys
sys.path.insert(0, "sdk/typescript/test")
from installed.archive import verify_archive
verify_archive(sys.argv[1], sys.argv[2])
PYTHON
shasum -a 256 "${tarball[0]}" "$package"/node/noctium_node.node "$web/noctium_witness_bg.wasm"
.lake/build/bin/noctium compile tests/WitnessSource.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --emit control --bindings typescript --output "$work/compiled"
bash scripts/proofs/check-sdk-inventory.sh "$work" "$work/compiled"
node sdk/typescript/test/check-operation.mjs "$work" "$fixture/bundle"
python3 -B sdk/typescript/test/check-replay-evidence.py "$work/operation.json"
cp "$work/compiled/bindings/typescript/TypedWitness.ScalarWitness.claim.ts" \
  "$sdk/test/proof/recover.ts" "$sdk/test/proof/app.ts" "$work/"
shasum -a 256 "$work"/*.ts
cp sdk/node/tests/contract-request.mjs "$work/"
cp sdk/node/tests/localnet-replay.mjs "$work/native.mjs"
cp "$fixture/web/srs" "$fixture/web/client.json" sdk/web/tests/{witness-smoke.html,browser-localnet.ts} "$web/"
cp sdk/web/tests/transaction-replay.mjs "$web/witness-smoke.js"
cp "$sdk/test/proof/k7.mjs" "$work/"
cp "$work/k7.mjs" "$web/"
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
import {k7} from "./sdk/typescript/test/proof/k7.mjs"
const [fixture, web] = process.argv.slice(2)
const manifest = readFileSync(join(fixture, "bundle/manifest.json"))
if (createHash("sha256").update(manifest).digest("hex") !== k7.trustedManifestSha256)
  throw Error("incorrect K7 manifest")
for (const {path} of JSON.parse(manifest).entries) {
  const output = join(web, "bundle", path)
  mkdirSync(dirname(output), {recursive: true})
  copyFileSync(join(fixture, "bundle", path), output)
}
writeFileSync(join(web, "bundle/manifest.json"), manifest)
JS
"$sdk/node_modules/.bin/tsc" --strict --target ES2022 --module ES2022 --moduleResolution bundler \
  --lib ES2022,ESNext.Disposable,WebWorker "$web/browser-localnet.ts"
"$sdk/node_modules/.bin/tsc" --strict --exactOptionalPropertyTypes --noUncheckedIndexedAccess \
  --target ES2022 --module ESNext --moduleResolution bundler --noEmit "$work"/*.ts
node "$sdk/test/shared-client.mjs" "$work"
(
  cd "$work"
  node --input-type=module <<'JS'
import assert from "node:assert/strict"
import {writeFileSync} from "node:fs"
import {protocolVersions} from "@noctium/sdk"
import {k7} from "./k7.mjs"
const versions = {...protocolVersions, hostContextVersion: k7.hostContext.protocolVersion}
assert.deepEqual(versions, {sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2, hostContextVersion: 1})
writeFileSync("protocols.json", JSON.stringify(versions), {flag: "wx"})
JS
)
python3 -B sdk/typescript/test/localnet.py "$work"
