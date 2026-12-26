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
  0:|1:--policy-only) ;;
  1:--with-proofs)
    export NOCTIUM_ELIGIBILITY_PAIR_SRS_DIR="$NOCTIUM_CHECKOUT/build/verified-params"
    parameter="$NOCTIUM_ELIGIBILITY_PAIR_SRS_DIR/bls_midnight_2p9"
    [[ -s "$parameter" ]] || { echo "missing parameter: $parameter" >&2; exit 1; }
    tests+=(--test eligibility_escrow_proof_pair) ;;
  *) echo "usage: $0 [--policy-only | --with-proofs]" >&2; exit 2 ;;
esac

mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/eligibility-pair.XXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
bash scripts/proofs/build-eligibility-escrow.sh "$scratch"
lake build Noctium.Verification.AtomicPair Noctium.Verification.NativeRelationJson Noctium.Verification.GenericStateExportAudit
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
for module in examples/EligibilityEscrow proofs/EligibilityEscrow proofs/EligibilityEscrowVerification \
    proofs/EligibilityEscrowArtifact proofs/EligibilityEscrowPayoutBridge \
    proofs/EligibilityEscrowLinkedFunctional proofs/EligibilityEscrowLinkedPrivacy \
    proofs/EligibilityEscrowAtomicPair proofs/EligibilityEscrowAtomicPairExamples \
    proofs/EligibilityEscrowLinkedAdequacy proofs/EligibilityEscrowLinkedRefusal \
    proofs/EligibilityEscrowAtomicPairNegative proofs/EligibilityEscrowAtomicDecoded \
    proofs/EligibilityEscrowAtomicDecodedRefusal proofs/EligibilityEscrowAtomicBeneficiary \
    proofs/EligibilityEscrowCommittedComparison; do
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/$module.olean" "$module.lean"
done
lean -DwarningAsError=true -o "$scratch/EscrowLinkedEvidence.olean" \
  scripts/proofs/EscrowLinkedEvidence.lean > "$scratch/report.json"
python3 -B scripts/proofs/check-escrow-linked-evidence.py "$scratch" "$(lake env which leanexport)"
mkdir "$scratch/atomic-pair"
lean -DwarningAsError=true -o "$scratch/EscrowAtomicPairEvidence.olean" \
  scripts/proofs/EscrowAtomicPairEvidence.lean > "$scratch/atomic-pair/report.json"
python3 -B scripts/proofs/check-escrow-linked-evidence.py "$scratch/atomic-pair" "$(lake env which leanexport)" --atomic-pair
python3 -B tests/test_escrow_linked_evidence.py "$scratch/report.json"
policy=docs/development/escrow-linked-policy-candidate.json
policy_pin=e4074aaad710837633a37cf4cecd7ee43cf21aefdb7c10ff0d8d0e37dc72832d
python3 -B scripts/proofs/check-escrow-linked-policy.py --candidate "$policy" \
  --candidate-sha256 "$policy_pin" --artifacts "$scratch/artifacts"
python3 -B tests/test_escrow_linked_policy.py "$policy" "$policy_pin" "$scratch/artifacts"
cat > "$scratch/PayoutAxioms.lean" <<'LEAN'
import Lean
import proofs.EligibilityEscrowPayoutBridge
open Lean Noctium.EligibilityEscrowPayoutBridge
run_cmd do
  for root in [``payout_projection, ``pair_commits_iff_standalone_and_linked,
      ``composed_commit_obeys_standalone_policy, ``composed_commit_has_standalone_execution,
      ``mismatched_child_blocks_pair] do
    for name in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unapproved axiom {name} in {root}"
LEAN
lean --root="$scratch" "$scratch/PayoutAxioms.lean"
lean -DwarningAsError=true --run scripts/proofs/EligibilityEscrowCommittedComparison.lean "$scratch/artifacts"
# Start both reductions from the original funded state. Do not slice a saved trace.
run_escrow_sequence() {
  local variant=$1
  shift
  lean -DwarningAsError=true --run scripts/proofs/EscrowLinkedSourceSequence.lean \
    "$@" > "$scratch/$variant-source.json"
  lean -DwarningAsError=true --run scripts/proofs/EligibilityEscrowLinkedSequence.lean \
    "$scratch/artifacts" "$@" > "$scratch/$variant-decoded.json"
}
run_escrow_sequence full
run_escrow_sequence reduced --reduced
python3 -B scripts/proofs/check-linked-escrow-sequence.py \
  --source-trace "$scratch/full-source.json" --decoded-trace "$scratch/full-decoded.json" \
  --reduced-source-trace "$scratch/reduced-source.json" --reduced-decoded-trace "$scratch/reduced-decoded.json"
if [[ ${1:-} == --policy-only ]]; then
  echo "Checked linked policy and emitted artifacts. No Rust execution or ledger submission."
  exit 0
fi
if [[ ${1:-} == --with-proofs ]]; then
  # Reuse one proof run only for identical artifacts, including the manifest.
  lean --run NoctiumMain.lean compile examples/EligibilityEscrowComposition.lean \
    --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
    --emit ledger --emit witness --output "$scratch/comparison" --dedup-range-checks
  diff -qr "$scratch/artifacts" "$scratch/comparison"
  rm -rf -- "$scratch/comparison"
  echo "Escrow comparison reuse matches the default build byte for byte"
fi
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
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output "$scratch/mutant"
export NOCTIUM_ELIGIBILITY_PAIR_DIR="$scratch/artifacts"
export NOCTIUM_ELIGIBILITY_MUTANT_DIR="$scratch/mutant"
export NOCTIUM_ASSEMBLED_REGISTRY_FIELDS="$scratch/assembled-registry-fields.json"
export NOCTIUM_ASSEMBLED_VAULT_FIELDS="$scratch/assembled-vault-fields.json"
export NOCTIUM_REGISTRY_FIELDS="$scratch/proved-registry-fields.json"
export NOCTIUM_VAULT_FIELDS="$scratch/proved-vault-fields.json"
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
 "${tests[@]}" \
  -- --ignored --exact --nocapture | tee "$scratch/pair-tests.log"
# Cargo also accepts a program that runs no test.
passed=$(grep -Ec '^test result: ok\. [1-9]' "$scratch/pair-tests.log" || true)
if (( passed != ${#tests[@]} / 2 )); then
  echo "tests ran in $passed of $(( ${#tests[@]} / 2 )) programs" >&2
  exit 1
fi
echo "Comparing checked assembly statements against Lean"
lean -D warningAsError=true --run scripts/proofs/EligibilityRegistryFields.lean \
  "$NOCTIUM_ASSEMBLED_REGISTRY_FIELDS" "$NOCTIUM_ASSEMBLED_VAULT_FIELDS"
if [[ ${1:-} == --with-proofs ]]; then
  echo "Comparing the proved intent statements against Lean"
  lean -D warningAsError=true --run scripts/proofs/EligibilityRegistryFields.lean \
    "$NOCTIUM_REGISTRY_FIELDS" "$NOCTIUM_VAULT_FIELDS"
fi
