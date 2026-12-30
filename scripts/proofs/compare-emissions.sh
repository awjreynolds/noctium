#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
lake build noctium
mkdir -p .lake/build/lib/lean/examples/openzeppelin build/experiments
lake env lean -o .lake/build/lib/lean/examples/openzeppelin/ConfidentialToken.olean examples/openzeppelin/ConfidentialToken.lean
scratch=$(mktemp -d build/experiments/emissions.XXXXXXXX)
trap 'rm -rf -- "${scratch:?}"' EXIT
mkdir "$scratch/emissions"
export NOCTIUM_PIN_REVIEW=$scratch/review-pins
python3 -B scripts/proofs/pin_review.py emissions "$scratch/emissions"
echo "every reviewed emission has its digest"
