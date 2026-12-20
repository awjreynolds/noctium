#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 || $1 != /* || -e $1 || -L $1 ]]; then
  echo "usage: $0 /absolute/path/to/new-bundle-parent" >&2
  exit 2
fi
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
python3 -B scripts/proofs/build-verifier-maintenance-bundles.py "$1"
