#!/usr/bin/env bash
# Check the two actual source operations, their Lean claim scope, and one native intent.
set -euo pipefail
cd "$(dirname "$0")/../.."
repo="$PWD"
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
export CARGO_NET_OFFLINE=true
export CARGO_PROFILE_TEST_DEBUG=0
tests=(--test eligibility_escrow_composition)
case "$#:${1:-}" in
  0:) ;;
  1:--with-proofs)
    export NOCTIUM_ELIGIBILITY_PAIR_SRS_DIR="$NOCTIUM_CHECKOUT/build/verified-params/ledger-9-zkir-321"
    for k in 8 9; do
      parameter="$NOCTIUM_ELIGIBILITY_PAIR_SRS_DIR/bls_midnight_2p$k"
      [[ -s "$parameter" ]] || { echo "missing parameter: $parameter" >&2; exit 1; }
    done
    tests+=(--test eligibility_escrow_proof_pair) ;;
  *) echo "usage: $0 [--with-proofs]" >&2; exit 2 ;;
esac

mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/eligibility-pair.XXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch/examples" "$scratch/proofs" "$scratch/artifacts"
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
emit_pair() {
  local output="$1"
  shift
  lean --run NoctiumMain.lean compile examples/EligibilityEscrowComposition.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --output "$output" "$@"
}
emit_pair "$scratch/artifacts"
if [[ ${1:-} == --with-proofs ]]; then
  # Reuse one proof run only for identical artifacts, including the manifest.
  emit_pair "$scratch/comparison" --dedup-range-checks
  diff -qr "$scratch/artifacts" "$scratch/comparison"
  rm -rf -- "$scratch/comparison"
  echo "Escrow comparison reuse matches the default build byte for byte"
fi
bash scripts/proofs/check-eligibility-registry-native.sh "$scratch"
for module in EscrowVault{Groups,Guards,Selector,Relation,Completeness,Payout,Execution,Identity,Schedule,Operation,Address}; do
  lean -D Elab.async=false -D warningAsError=true \
    -o "$scratch/proofs/$module.olean" "proofs/$module.lean"
done
for module in EligibilityEscrowPair EligibilityEscrowPairHistory EligibilityEscrowPreview EligibilityEscrowHeaders; do
  lean -D Elab.async=false -D warningAsError=true \
    -o "$scratch/proofs/$module.olean" "proofs/$module.lean"
done
lean -D warningAsError=true --run scripts/proofs/EscrowVaultCheck.lean \
  "$scratch/artifacts/EscrowVault.release.zkir" "$scratch/artifacts/EscrowVault.release.impact.json"
python3 - "$repo/examples/EligibilityEscrowComposition.lean" \
  "$scratch/EligibilityEscrowCompositionMutation.lean" <<'PY'
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
write = "    write credited := funded\n"
if source.count(write) != 1:
    raise SystemExit("credit mutation no longer names one source effect")
Path(sys.argv[2]).write_text(source.replace(write, "", 1))
PY
lean --run NoctiumMain.lean compile "$scratch/EligibilityEscrowCompositionMutation.lean" \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$scratch/mutant"
export NOCTIUM_ELIGIBILITY_PAIR_DIR="$scratch/artifacts"
export NOCTIUM_ELIGIBILITY_MUTANT_DIR="$scratch/mutant"
export NOCTIUM_REGISTRY_FIELDS="$scratch/registry-fields.json"
export NOCTIUM_VAULT_FIELDS="$scratch/vault-fields.json"
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 "${tests[@]}" \
  -- --ignored --exact --nocapture
if [[ ${1:-} == --with-proofs ]]; then
  lean -D warningAsError=true --run scripts/proofs/EligibilityRegistryFields.lean \
    "$NOCTIUM_REGISTRY_FIELDS" "$NOCTIUM_VAULT_FIELDS"
fi
