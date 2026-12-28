#!/usr/bin/env bash
# Stage the checked SDK constructor frames and tagged deploy actions for localnet.
set -euo pipefail
umask 077

if [[ ( $# != 2 && ( $# != 3 || $3 != --produce ) ) || -e "$1" || -L "$1" || ! -f "$2" ]]; then
  echo "usage: $0 NEW_OUTPUT_DIRECTORY K9_SRS_FILE" >&2
  exit 2
fi
output=$1
srs=$2
if [[ "$output" != /* ]]; then output="$PWD/$output"; fi
if [[ "$srs" != /* ]]; then srs="$PWD/$srs"; fi

cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH

mkdir "$output"
lake build noctium
.lake/build/bin/noctium compile contracts/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --emit control --bindings typescript --output "$output/first"
bash scripts/proofs/check-sdk-inventory.sh "$output" "$output/first"

inspect="$output/inspect-abi"
mkdir "$inspect"
bash scripts/proofs/build-sdk-inspect-client.sh "$output/ctor" "$inspect/client"
binding="$inspect/client/dist/ConstructorPreflight.inspect.js"
node sdk/typescript/test/generated/constructor-frames.mjs "$binding" > "$inspect/constructor.ndjson"
bash scripts/proofs/check-sdk-initializer-deployment.sh "$output" "$srs" "${@:3}"
