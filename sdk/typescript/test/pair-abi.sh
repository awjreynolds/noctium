#!/usr/bin/env bash
# Compare fresh generated clients with the Lean projected wire values.
set -euo pipefail
cd "$(dirname "$0")/../../.."
bindings=${1:?expected a WitnessSource output directory}/bindings/typescript
expected=${2:?expected Lean JSON lines}
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/pair-abi.XXXXXX")
trap 'rm -rf "$work"' EXIT
sdk="$PWD/sdk/typescript"
package="$work/node_modules/@noctium/sdk"
mkdir -p "$package" "$work/src"
cp "$sdk/package.json" "$package/"
printf '{"type":"module"}\n' > "$work/package.json"
tsc="$sdk/node_modules/.bin/tsc"
"$tsc" -p "$sdk/tsconfig.json" --outDir "$package/dist"
cp "$bindings"/TypedWitness.{PairWitness,PairCallArguments}.claim.ts "$work/src/"
"$tsc" --strict --target ES2022 --module NodeNext --lib ES2022 --exactOptionalPropertyTypes \
  --noUncheckedIndexedAccess --outDir "$work/dist" "$work"/src/*.ts
cp "$sdk/test/generated/pair-abi.mjs" "$work/dist/"
node "$work/dist/pair-abi.mjs" "$work/invalid.json" > "$work/client.jsonl"
lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKPairABI.lean "$work/invalid.json"
node --input-type=module - "$expected" "$work/client.jsonl" <<'JS'
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
const rows = path => readFileSync(path, "utf8").trimEnd().split("\n").map(line => JSON.parse(line))
const [lean, client] = process.argv.slice(2).map(rows)
assert.equal(lean.length, 512)
assert.equal(client.length, 512)
for (const [index, row] of lean.entries()) {
  assert.equal(row.amount, Math.floor(index / 2))
  assert.equal(row.okay, Boolean(index % 2))
  assert.deepEqual(client[index], row)
}
console.log("Both generated pair codecs matched all 512 Lean encodings.")
JS
