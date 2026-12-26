#!/usr/bin/env bash
# Build the value reuse theorems and run every test of them, including the tests
# that import example contracts. The tests are named here, so a missing, empty or
# unlisted one fails. No proving tool or network is used.
set -euo pipefail
if [[ $# != 0 ]]; then
  echo "usage: $0" >&2
  exit 2
fi
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
tests=(Coordinates Evaluator Exact Free Hits Joins Leaves Packing Shipped Sites)
for test in "${tests[@]}"; do
  if ! grep -qE '^(#guard|example|run_meta)' "tests/Reuse$test.lean"; then
    echo "tests/Reuse$test.lean is missing or checks nothing" >&2
    exit 1
  fi
done
for source_file in tests/Reuse*.lean; do
  test=${source_file#tests/Reuse}
  if [[ " ${tests[*]} " != *" ${test%.lean} "* ]]; then
    echo "$source_file is not listed in $0" >&2
    exit 1
  fi
done

source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/reuse-theorems.XXXXXXXX")
trap 'rm -rf -- "${scratch:?}"' EXIT

unset LEAN_PATH LEAN_SRC_PATH
modules=()
for source_file in Noctium/Verification/Reuse*.lean; do
  module=${source_file%.lean}
  modules+=("${module//\//.}")
done

# Follow each import. Lake builds the Noctium modules. Every other source file of
# this repository, such as an example, is compiled below, after what it imports.
sources=()
follow() {
  local import path
  while read -r import; do
    path=${import//.//}
    if [[ $import == Noctium || $import == Noctium.* ]]; then
      modules+=("$import")
    elif [[ -f $path.lean && " ${sources[*]-} " != *" $path "* ]]; then
      follow "$path.lean"
      sources+=("$path")
    fi
  done < <(sed -nE 's/^(public +)?(meta +)?import +(all +)?([^ ]+).*/\4/p' "$1")
}
for test in "${tests[@]}"; do
  follow "tests/Reuse$test.lean"
done

lake build "${modules[@]}" >&2
LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
export LEAN_PATH
for path in "${sources[@]}"; do
  mkdir -p "$scratch/$(dirname "$path")"
  lean -D Elab.async=false -D warningAsError=true -o "$scratch/$path.olean" "$path.lean" >&2
done
for test in "${tests[@]}"; do
  lean -D warningAsError=true "tests/Reuse$test.lean"
  echo "tests/Reuse$test.lean passed"
done
