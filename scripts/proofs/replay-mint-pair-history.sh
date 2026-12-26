#!/usr/bin/env bash
# Replay the serial source proofs independently of the pinned native case.
set -euo pipefail
case "$#:${1:-}" in
  0:|1:--with-native) ;;
  *) echo "usage: $0 [--with-native]" >&2; exit 2 ;;
esac
umask 077
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/mint-history.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
source scripts/proofs/mint-source-closure.sh \
  proofs.ConfidentialTokenMintPairTotals proofs.ConfidentialTokenMintDeploymentBoundary \
  proofs.ConfidentialTokenMintCertifiedPairIdentityControls proofs.ConfidentialTokenMintCertifiedPairWitnessControls
cat > "$scratch/Axioms.lean" <<'EOF'
import Lean
import proofs.ConfidentialTokenMintCertifiedPairWitnessControls
import proofs.ConfidentialTokenMintDeploymentBoundary
import proofs.ConfidentialTokenMintCertifiedPairIdentityControls
import proofs.ConfidentialTokenMintCertifiedPair
import proofs.ConfidentialTokenMintPairTotals

open Lean

run_cmd do
  let roots := [
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.WitnessControls.claim_does_not_determine_callee_successor,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.WitnessControls.separate_mint_seeds_commit,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.WitnessControls.mint_seed_refusal_preserves_pair,
    ``OpenZeppelinPort.ConfidentialTokenMintDeploymentBoundary.check_sound,
    ``OpenZeppelinPort.ConfidentialTokenMintDeploymentBoundary.rejects_unchecked,
    ``OpenZeppelinPort.ConfidentialTokenMintDeploymentBoundary.reviewed_credit,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.IdentityControls.substituted_mint_artifact_refused,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.IdentityControls.substituted_verifier_key_refused,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.source_calls,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.committed_credit,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.unreviewed,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.replay,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.callee_refusal,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.Controls.fixture_commits,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.Controls.accepts_pair_refuses_replay_and_substitution,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.Controls.refuses_colliding_recipient_and_callee_overflow,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.Controls.refuses_missing_supply_or_credit,
    ``OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.Controls.refuses_missing_increment,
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

# Expose the producer modules only to the exporter. The checker imports its
# trusted Lake dependencies and reconstructs all candidate declarations from data.
lake build Noctium.Verification.GenericStateExportAudit
isolated_lean -DwarningAsError=true -o "$scratch/oleans/MintCertifiedPairEvidence.olean" \
  scripts/proofs/MintCertifiedPairEvidence.lean > "$scratch/report.json"
cat > "$scratch/export-mint" <<'EXPORT'
#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$MINT_OLEANS:$LEAN_PATH"
exec "$MINT_EXPORTER" "$@"
EXPORT
chmod 700 "$scratch/export-mint"
MINT_EXPORTER="$(lake env which leanexport)" MINT_OLEANS="$scratch/oleans" LEAN_PATH="$base_lean_path" \
  python3 -B scripts/proofs/check-mint-certified-evidence.py "$scratch" "$scratch/export-mint"
python3 -B tests/test_mint_certified_evidence.py "$scratch/report.json"

target=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
export LEAN_PATH="$scratch/oleans:$base_lean_path"
token="$scratch/oleans/examples/openzeppelin/ConfidentialToken.olean"
# A second Lake environment would put modules that another script left in
# .lake/build/lib/lean ahead of these isolated ones, here and in the compiler.
export NOCTIUM_USE_LEAN_PATH=1
lean --deps examples/openzeppelin/ConfidentialTokenComposition.lean > "$scratch/imports"
grep -Fxq "$token" "$scratch/imports" || { echo "stale mint import" >&2; exit 1; }
for name in ConfidentialToken ConfidentialTokenComposition; do
  lean --run NoctiumMain.lean compile "examples/openzeppelin/$name.lean" \
    --target "$target" --emit ledger --emit witness --output "$scratch/$name"
done
caller="$scratch/ConfidentialTokenComposition/OpenZeppelinPort.TokenMinter.claimMint"
mint="$scratch/ConfidentialToken/OpenZeppelinPort.ConfidentialToken.mint"
isolated_lean -DwarningAsError=true --run scripts/proofs/MintReviewBytes.lean "$target" \
  "$caller.impact.json" "$caller.zkir" "$mint.impact.json" "$mint.zkir"

recorded_digest=$(python3 -B scripts/proofs/check-funded-mint-evidence-join.py \
  --funded-report "$scratch/funded-report.json")
isolated_lean -DwarningAsError=true --run scripts/proofs/MintReviewBytes.lean \
  --recorded "$scratch/funded-report.json" "$recorded_digest" "$target" \
  "$caller.impact.json" "$caller.zkir" "$mint.impact.json" "$mint.zkir"

if [[ ${1:-} == --with-native ]]; then
  ln -s "$scratch/ConfidentialTokenComposition" "$scratch/caller"
  ln -s "$scratch/ConfidentialToken" "$scratch/callee"
  NOCTIUM_MINT_BINDING_ARTIFACTS="$scratch" \
    python3 -B scripts/proofs/run-native-assurance.py confidential_token \
      mint_seed_owners::confidential_token_mint_independent_seed_offers \
      -- --ignored --exact --nocapture | tee "$scratch/seed-offers.log"
  grep -Fxq 'test mint_seed_owners::confidential_token_mint_independent_seed_offers ... ok' \
    "$scratch/seed-offers.log"
fi
