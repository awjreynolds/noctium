#!/usr/bin/env bash
# Write the Lean processor matrix of one SDK operation to OUTPUT/matrix.tsv.
set -euo pipefail
[[ $# == 2 && $1 =~ ^(Pair|Caller|Inspect)$ ]] || {
  echo "usage: $0 Pair|Caller|Inspect OUTPUT" >&2
  exit 2
}
cd "$(dirname "$0")/../.."
driver="scripts/proofs/SDK${1}ProcessorMatrix.lean"
mkdir -p "$2"
output=$(cd "$2" && pwd -P)
imports=$(mktemp -d "$output/imports.XXXXXX")
trap 'find "$imports" -depth -delete' EXIT
export LEAN_PATH
LEAN_PATH="$imports:$(lake env printenv LEAN_PATH)"

# Compile the repository modules that a file imports, each after its own imports.
build_imports() {
  local name path
  while read -r name; do
    path=${name//./\/}
    [[ -f "$path.lean" && ! -f "$imports/$path.olean" ]] || continue
    build_imports "$path.lean"
    mkdir -p "$(dirname "$imports/$path")"
    lean -DElab.async=false -DwarningAsError=true -o "$imports/$path.olean" "$path.lean"
  done < <(sed -nE 's/^(public )?import ((proofs|tests|examples)\.[^ ]+).*/\2/p' "$1")
}

build_imports "$driver"
lean -DElab.async=false -DwarningAsError=true --run "$driver" >"$output/matrix.tsv"
