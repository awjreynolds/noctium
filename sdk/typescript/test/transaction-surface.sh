#!/usr/bin/env bash
# Compile in private scratch to avoid comparing to stale package output.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/sdk-surface.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/test"
cp sdk/typescript/test/transaction-surface.mjs "$scratch/test/"
printf '{"type":"module"}\n' > "$scratch/package.json"
sdk/typescript/node_modules/.bin/tsc -p sdk/typescript/tsconfig.json --outDir "$scratch/dist"
node "$scratch/test/transaction-surface.mjs" "${1:?Pass the freshly generated Lean TSV}"
