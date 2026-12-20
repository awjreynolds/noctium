#!/usr/bin/env bash
# Compile fresh pair bindings against the SDK in this checkout.
set -euo pipefail
artifacts=${1:?expected compiler output directory}
client_dir=${2:?expected client output directory}
sdk="$(cd "$(dirname "$0")/../.." && pwd)/sdk/typescript"
package="$client_dir/node_modules/@noctium/sdk"
mkdir -p "$package" "$client_dir/src"
cp "$sdk/package.json" "$package/"
printf '{"type":"module"}\n' > "$client_dir/package.json"
tsc="$sdk/node_modules/.bin/tsc"
"$tsc" -p "$sdk/tsconfig.json" --outDir "$package/dist"
bindings=(TypedWitness.PairWitness.claim.ts TypedWitness.PairCallArguments.claim.ts)
sources=()
for name in "${bindings[@]}"; do
  cp "$artifacts/bindings/typescript/$name" "$client_dir/src/"
  sources+=("$client_dir/src/$name")
done
"$tsc" --strict --target ES2022 --module NodeNext --lib ES2022 --exactOptionalPropertyTypes \
  --noUncheckedIndexedAccess --outDir "$client_dir/dist" "${sources[@]}"
