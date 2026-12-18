#!/usr/bin/env bash
# Compare fresh SDK output without reading or rebuilding the installed package.
set -euo pipefail
if [[ $# != 1 || ! -f $1 ]]; then
  echo "usage: bash sdk/typescript/test/recovery-callbacks.sh LEAN_TSV" >&2
  exit 2
fi
tsv=$1
if [[ $tsv != /* ]]; then tsv=$PWD/$tsv; fi
cd "$(dirname "$0")/../../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/sdk-callbacks.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/test"
cp sdk/typescript/test/{recovery-callbacks.mjs,recovery-rejections.test.mjs} "$scratch/test/"
printf '{"type":"module"}\n' > "$scratch/package.json"
sdk/typescript/node_modules/.bin/tsc -p sdk/typescript/tsconfig.json --outDir "$scratch/dist"
node "$scratch/test/recovery-callbacks.mjs" "$tsv"
node --test "$scratch/test/recovery-rejections.test.mjs"
