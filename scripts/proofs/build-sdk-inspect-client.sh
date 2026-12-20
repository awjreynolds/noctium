#!/usr/bin/env bash
# Compile the generated inspection and constructor codecs against this checkout.
set -euo pipefail
ctor=${1:?compiler output}
client=${2:?new client directory}
sdk="$PWD/sdk/typescript"
mkdir "$client"
package="$client/node_modules/@noctium/sdk"
mkdir -p "$package" "$client/src"
cp "$sdk/package.json" "$package/"
printf '{"type":"module"}\n' > "$client/package.json"
tsc="$sdk/node_modules/.bin/tsc"
"$tsc" -p "$sdk/tsconfig.json" --outDir "$package/dist"
cp "$ctor/bindings/typescript/ConstructorPreflight.inspect.ts" "$client/src/"
"$tsc" --strict --target ES2022 --module NodeNext --lib ES2022 --exactOptionalPropertyTypes \
  --noUncheckedIndexedAccess --outDir "$client/dist" "$client/src/ConstructorPreflight.inspect.ts"
