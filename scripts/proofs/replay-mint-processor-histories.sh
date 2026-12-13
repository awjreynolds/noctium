#!/usr/bin/env bash
# Recheck four source-history shapes with the exact upstream mint processor.
set -euo pipefail
cd "$(dirname "$0")/../.."
test -f "${NOCTIUM_MINT_PROOF_SRS:?set the official K15 SRS path}"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/mint-processor.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Semantics
lake env lean proofs/ConfidentialTokenMintHistoryExamples.lean
mkdir "$scratch/artifacts"
lake env lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$scratch/artifacts"
python3 -B scripts/proofs/check-confidential-token-mint.py \
  --artifacts "$scratch/artifacts"
NOCTIUM_MINT_ARTIFACTS="$scratch/artifacts" \
  python3 -B scripts/proofs/run-native-assurance.py confidential_token \
  confidential_token_mint_upstream_history_matrix -- --ignored --exact --nocapture
