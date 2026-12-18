#!/usr/bin/env bash
# Compare fresh transport traces with the recovery read model.
set -euo pipefail
if [[ $# != 1 || ! -f $1 ]]; then
  echo "usage: bash sdk/typescript/test/recovery-read.sh LEAN_TSV" >&2
  exit 2
fi
tsv=$1
if [[ $tsv != /* ]]; then tsv=$PWD/$tsv; fi
cd "$(dirname "$0")/../../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/sdk-recovery-read.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/test"
cp sdk/typescript/test/{recovery-read.mjs,recovery-read-epoch.test.mjs} "$scratch/test/"
cp sdk/typescript/package.json "$scratch/package.json"
sdk/typescript/node_modules/.bin/tsc -p sdk/typescript/tsconfig.json --outDir "$scratch/dist"
node "$scratch/test/recovery-read.mjs" "$tsv"
node --test "$scratch/test/recovery-read-epoch.test.mjs"
