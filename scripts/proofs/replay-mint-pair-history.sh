#!/usr/bin/env bash
# Replay the serial source proofs independently of the pinned native case.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/mint-history.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
source scripts/proofs/mint-source-closure.sh --proof-only proofs.ConfidentialTokenMintPairTotals
cat > "$scratch/Axioms.lean" <<'EOF'
import Lean
import proofs.ConfidentialTokenMintPairTotals

open Lean

run_cmd do
  let roots := [
    ``OpenZeppelinPort.ConfidentialTokenMintPairHistory.refused,
    ``OpenZeppelinPort.ConfidentialTokenMintPairHistory.spent_history,
    ``OpenZeppelinPort.ConfidentialTokenMintPairHistory.replay_after,
    ``OpenZeppelinPort.ConfidentialTokenMintPairHistory.accounting,
    ``OpenZeppelinPort.ConfidentialTokenMintPairHistory.log_reviewed,
    ``OpenZeppelinPort.ConfidentialTokenMintPairHistory.retry_at_cap,
    ``OpenZeppelinPort.ConfidentialTokenMintPairHistory.overflow_unchanged,
    ``OpenZeppelinPort.ConfidentialTokenMintPairCredits.recipient_credit,
    ``OpenZeppelinPort.ConfidentialTokenMintPairCredits.credits_at_cap,
    ``OpenZeppelinPort.ConfidentialTokenMintPairTotals.listed,
    ``OpenZeppelinPort.ConfidentialTokenMintPairTotals.reconcile,
    ``OpenZeppelinPort.ConfidentialTokenMintPairTotals.supply]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    logInfo m!"{root} axioms: {axioms}"
    for name in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unapproved axiom {name} in {root}"
EOF
isolated_lean "$scratch/Axioms.lean"
