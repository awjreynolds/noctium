#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 0 ]]; then
  echo "usage: $0" >&2
  exit 2
fi
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/row-constraints.XXXXXXXX")
trap 'rm -rf -- "${scratch:?}"' EXIT
lake build Noctium.EntryPointHash Noctium.Zkir.Meaning Noctium.Zkir.Row.Read >&2
cargo run --locked --manifest-path runtime/Cargo.toml --example row_constraints > "$scratch/cases"
[[ $(wc -l < "$scratch/cases") -eq 569 ]]
lake env lean -D warningAsError=true --run scripts/proofs/CompareRowConstraints.lean "$scratch/cases"
