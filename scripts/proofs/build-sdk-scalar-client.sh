#!/usr/bin/env bash
# Compile the freshly emitted claim binding against the local SDK sources.
set -euo pipefail
cd "$(dirname "$0")/../.."
scratch=${1:?expected scalar replay directory}
work="$scratch/scalar-conformance/client"
sdk="$PWD/sdk/typescript"
package="$work/node_modules/@noctium/sdk"
mkdir -p "$package" "$work/src"
cp "$sdk/package.json" "$package/"
printf '{"type":"module"}\n' > "$work/package.json"
tsc="$sdk/node_modules/.bin/tsc"
"$tsc" -p "$sdk/tsconfig.json" --outDir "$package/dist"
cp "$scratch/first/bindings/typescript/TypedWitness.ScalarWitness.claim.ts" "$work/src/"
"$tsc" --strict --target ES2022 --module NodeNext --lib ES2022 --exactOptionalPropertyTypes \
  --noUncheckedIndexedAccess --outDir "$work/dist" "$work"/src/*.ts
