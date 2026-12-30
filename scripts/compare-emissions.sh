#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lake build noctium
mkdir -p .lake/build/lib/lean/examples/openzeppelin build/experiments
lake env lean -o .lake/build/lib/lean/examples/openzeppelin/ConfidentialToken.olean examples/openzeppelin/ConfidentialToken.lean
output=${1:-}
if [[ -z $output ]]; then
  scratch=$(mktemp -d build/experiments/emissions.XXXXXXXX)
  trap 'rm -rf -- "${scratch:?}"' EXIT
  output=$scratch/emissions
  export NOCTIUM_PIN_REVIEW=$scratch/review-pins
fi
: "${NOCTIUM_PIN_REVIEW:?set the folder for the review, or no difference is reported}"
mkdir "$output"
python3 -B scripts/proofs/pin_review.py emissions "$output"
