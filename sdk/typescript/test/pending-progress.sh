#!/usr/bin/env bash
# Compare the current SDK with the freshly emitted Lean progress traces.
set -euo pipefail
if [[ $# != 1 || ! -f $1 ]]; then
  echo "usage: bash sdk/typescript/test/pending-progress.sh LEAN_TSV" >&2
  exit 2
fi
tsv=$1
if [[ $tsv != /* ]]; then tsv=$PWD/$tsv; fi
cd "$(dirname "$0")/../../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/sdk-progress.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/test"
cp sdk/typescript/test/pending-progress.mjs "$scratch/test/"
printf '{"type":"module"}\n' > "$scratch/package.json"
sdk/typescript/node_modules/.bin/tsc -p sdk/typescript/tsconfig.json --outDir "$scratch/dist"
node --unhandled-rejections=strict "$scratch/test/pending-progress.mjs" "$tsv"
