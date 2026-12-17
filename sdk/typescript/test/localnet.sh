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
npm test --prefix sdk/typescript
npm test --prefix sdk/node
cargo +1.100.0 rustc --locked --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features localnet,zkir-321 --crate-type cdylib
cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features localnet,zkir-321 --example browser_localnet_provider
bash sdk/web/package.sh "$web"
.lake/build/bin/noctium compile tests/WitnessSource.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --bindings typescript --output "$work/compiled"
cp "$work/compiled/bindings/typescript/TypedWitness.ScalarWitness.claim.ts" \
  "$sdk/test/proof/recover.ts" "$sdk/test/proof/app.ts" "$work/"
mkdir -p "$work/node_modules/@noctium"
ln -s "$sdk" "$work/node_modules/@noctium/sdk"
cp "$fixture/web/srs" "$fixture/web/client.json" sdk/web/tests/{witness-smoke.html,browser-localnet.ts} "$web/"
cp sdk/web/tests/transaction-replay.mjs "$web/witness-smoke.js"
cp sdk/web/transaction.mjs "$sdk/test/proof/k7.mjs" "$web/"
mkdir "$web/sdk"
cp "$sdk"/dist/*.js "$web/sdk/"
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
"$sdk/node_modules/.bin/tsc" --strict --target ES2022 --module ESNext --moduleResolution bundler \
  --noEmit "$work"/*.ts
"$sdk/node_modules/.bin/esbuild" "$work/recover.ts" --bundle --format=esm --platform=node --outfile="$work/recover.mjs"
"$sdk/node_modules/.bin/esbuild" "$work"/*.ts --bundle --splitting --format=esm --platform=browser --outdir="$web"
python3 sdk/typescript/test/localnet.py "$work"
