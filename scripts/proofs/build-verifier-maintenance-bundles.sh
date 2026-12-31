#!/usr/bin/env bash
set -euo pipefail

current=
if [[ ${1:-} == --current ]]; then
  current=$1
  shift
fi
if [[ $# != 1 || $1 != /* || -e $1 || -L $1 ]]; then
  echo "usage: $0 [--current] /absolute/path/to/new-bundle-parent" >&2
  exit 2
fi
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
python3 -B scripts/proofs/build-verifier-maintenance-bundles.py ${current:+"$current"} "$1"
