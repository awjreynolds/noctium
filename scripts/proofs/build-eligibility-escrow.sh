#!/usr/bin/env bash
# Both replays supply a fresh, private work directory and clean it on exit.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
scratch=${1:?expected private replay directory}
[[ -d "$scratch" && "$scratch" = /* ]]
mkdir "$scratch/examples" "$scratch/proofs" "$scratch/artifacts"
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Semantics \
  Noctium.Verification Noctium.Verification.SourceEffects \
  Noctium.Verification.ArtifactCertificate Noctium.Verification.ImpactScheduleComparison \
  Noctium.Verification.ImpactPreviewBinding
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
lean -o "$scratch/examples/EligibilityEscrowComposition.olean" \
  examples/EligibilityEscrowComposition.lean
lean -D Elab.async=false -o "$scratch/proofs/EligibilityEscrowComposition.olean" \
  proofs/EligibilityEscrowComposition.lean
lean -D Elab.async=false -o "$scratch/proofs/EligibilityRegistryVerification.olean" \
  proofs/EligibilityRegistryVerification.lean
lean -D Elab.async=false -o "$scratch/proofs/EligibilityEscrowAuthenticated.olean" \
  proofs/EligibilityEscrowAuthenticated.lean
lean -D Elab.async=false -o "$scratch/proofs/EligibilityEscrowHistory.olean" \
  proofs/EligibilityEscrowHistory.lean
cat > "$scratch/Axioms.lean" <<'EOF'
import Lean
import proofs.EligibilityEscrowHistory
open Lean Noctium.EligibilityEscrowAuthenticated
run_cmd do
  for root in [``parameterized_pair_source_state_invariant, ``spent_history,
      ``history_one_release, ``funded_commit, ``funded_history, ``changed_child_then_funded] do
    let axioms ← Lean.collectAxioms root
    logInfo m!"{root} axioms: {axioms}"
    for name in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unapproved axiom {name} in {root}"
EOF
lean --root="$scratch" "$scratch/Axioms.lean"
lean --run NoctiumMain.lean compile examples/EligibilityEscrowComposition.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output "$scratch/artifacts"
bash scripts/proofs/check-eligibility-registry-native.sh "$scratch"
for module in StoredOperands EscrowVault{Groups,Guards,Selector,Relation,Completeness,Payout,Execution,Identity,Schedule,Operation,Address}; do
  lean -D Elab.async=false -D warningAsError=true \
    -o "$scratch/proofs/$module.olean" "proofs/$module.lean"
done
for module in EligibilityEscrowPair EligibilityEscrowPairHistory EligibilityEscrowPreview EligibilityEscrowHeaders EligibilityEscrowObserver; do
  lean -D Elab.async=false -D warningAsError=true \
    -o "$scratch/proofs/$module.olean" "proofs/$module.lean"
done
lean -D warningAsError=true --run scripts/proofs/EscrowVaultCheck.lean \
  "$scratch/artifacts/EscrowVault.release.zkir" "$scratch/artifacts/EscrowVault.release.impact.json"
