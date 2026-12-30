#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
sdk="$PWD/sdk/typescript"
out="$PWD/build/experiments/check-in"
mkdir -p "$out/node_modules/@noctium"
generated=$(mktemp -d "$out/generated.XXXXXXXX")
trap 'rm -rf "$generated"' EXIT
ln -sfn "$sdk" "$out/node_modules/@noctium/sdk"
"$sdk/node_modules/.bin/tsc" -p "$sdk"
cp examples/CheckIn/Contract.lean "$generated/Contract.lean"
.lake/build/bin/noctium compile "$generated/Contract.lean" \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --emit control --bindings typescript --output "$generated/output"
cp "$generated/output/bindings/typescript/CheckIn.arrive.ts" examples/CheckIn/app.ts "$out/"
sourceHash=$(shasum -a 256 "$generated/Contract.lean" | cut -d " " -f 1)
printf 'export const source = "%s"\n' "$sourceHash" > "$out/revision.ts"
"$sdk/node_modules/.bin/tsc" --strict --noEmit --target es2022 --module esnext --moduleResolution bundler "$out/app.ts"
"$sdk/node_modules/.bin/esbuild" "$out/app.ts" --bundle --format=esm --target=es2022 --outfile="$out/app.mjs"
