#!/usr/bin/env bash
# Local source workbench exercise. No proving key, wallet or ledger required.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
mode=${1:-exercise}
case "$mode:$#" in
  exercise:0|--model-digest:1) ;;
  --profile:2|--markdown:2)
    [[ $2 =~ ^[0-9a-f]{64}$ ]] || { echo "expected a model SHA-256" >&2; exit 2; } ;;
  *) echo "usage: $0 [--model-digest | --profile MODEL_SHA256 | --markdown MODEL_SHA256]" >&2; exit 2 ;;
esac
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/eligibility-workbench.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work"/{examples,proofs}
targets=(Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Verification Noctium.Verification.SourceEffects)
if [[ $mode != exercise ]]; then targets+=(Noctium.Verification.ExportAudit); fi
if [[ $mode == --profile || $mode == --markdown ]]; then
  targets+=(Noctium.Verification.ArtifactCertificate Noctium.Verification.ImpactScheduleComparison)
fi
lake build "${targets[@]}" >&2
LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
export LEAN_PATH
for file in examples/EligibilityEscrowComposition proofs/EligibilityEscrowComposition \
    proofs/EligibilityRegistryVerification proofs/EligibilityRegistryPrivacy; do
  lean -D Elab.async=false -o "$work/$file.olean" "$file.lean" >&2
done

proof() { lean --run NoctiumMain.lean proof "$@"; }
reject() {
  local reason=$1
  shift
  if proof "$@" >"$work/out" 2>"$work/error"; then
    echo "unexpected proof command success: $*" >&2
    exit 1
  fi
  test ! -s "$work/out"
  grep -F "$reason" "$work/error"
}

module=proofs.EligibilityRegistryVerification
operation=EligibilityRegistry.authorize
registry=Noctium.EligibilityRegistryVerification
policy=$registry.policy
location=examples/EligibilityEscrowComposition.lean:23:3
if [[ $mode != exercise ]]; then
  # Keep the fresh modules ahead of any older local examples after entering Lake.
  exporter=(lake env env "LEAN_PATH=$LEAN_PATH" leanexport proofs.EligibilityRegistryPrivacy --)
  "${exporter[@]}" Noctium.Verification.FunctionalObligation Noctium.Verification.PrivacyObligation \
    "$policy" Noctium.Contract.name Noctium.Entrypoint.name propext Classical.choice Quot.sound \
    >"$work/model.ndjson"
  if [[ $mode == --model-digest ]]; then
    shasum -a 256 "$work/model.ndjson" | awk '{print $1}'
    exit 0
  fi
  "${exporter[@]}" "$registry.functional" "$registry.privacy" >"$work/proofs.ndjson"
  export TMPDIR="$work" PYTHONDONTWRITEBYTECODE=1
  if ! python3 scripts/proofs/audit-source-proof.py --model-export "$work/model.ndjson" \
    --proof-export "$work/proofs.ndjson" --trusted-model-sha256 "$2" --policy "$policy" \
    --functional-proof "$registry.functional" --privacy-proof "$registry.privacy" >"$work/audit.json"; then
    cat "$work/audit.json" >&2
    exit 1
  fi
  printf '%s\n' 'import proofs.EligibilityRegistryPrivacy' 'open Noctium Noctium.Verification' \
    '#noctium_source_proof_coverage EligibilityRegistry' \
    '#noctium_source_proof_coverage EscrowVault' >"$work/Coverage.lean"
  lean --root="$work" "$work/Coverage.lean" >"$work/coverage.log"
  printf '%s\n' 'import proofs.EligibilityRegistryPrivacy' "#print axioms $registry.functional" \
    "#print axioms $registry.privacy" >"$work/Axioms.lean"
  lean --root="$work" "$work/Axioms.lean" >"$work/axioms.log"
  lean --run NoctiumMain.lean compile examples/EligibilityEscrowComposition.lean \
    --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
    --emit ledger --emit witness --output "$work/artifacts" >&2
  python3 scripts/proofs/report-eligibility-registry.py --work "$work" --trusted-model-sha256 "$2" >&2
  if [[ $mode == --profile ]]; then cat "$work/proof-profile.json"; else cat "$work/proof-profile.md"; fi
  exit 0
fi

# Keep challenges outside the model and role exports.
lean -D Elab.async=false -o "$work/proofs/EligibilityRegistryAdequacy.olean" \
  proofs/EligibilityRegistryAdequacy.lean
cat > "$work/Challenges.lean" <<'EOF'
import Lean
import proofs.EligibilityRegistryAdequacy
open Lean Noctium.EligibilityRegistryVerification Noctium.EligibilityRegistryAdequacy
run_cmd do
  for root in [``functional, ``privacy, ``all_outcomes_counterexample,
      ``impossible_enabled_invalidates_nonvacuity, ``impossible_enabled_progress_is_vacuous,
      ``overbroad_progress_fails_for_admissible_wrong_credential,
      ``overbroad_enabled_invalidates_progress,
      ``statusless_failure_is_not_the_real_postcondition] do
    let axioms ← Lean.collectAxioms root
    logInfo m!"{root} axioms: {axioms}"
    for name in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unapproved axiom {name} in {root}"
EOF
lean --root="$work" "$work/Challenges.lean"

proof scaffold "$module" "$operation" "$policy" functional >"$work/scaffold"
grep -F "$operation (entrypoint index 0) at $location" "$work/scaffold"
grep -Fx "theorem $policy.functionalScaffold : Noctium.Verification.FunctionalObligation $policy := by" "$work/scaffold"
grep -Fx "#noctium_register_functional $policy.functionalScaffold for $policy" "$work/scaffold"

# Fill only the body. Recheck the generated statement and registration in
# a fresh module so an unrelated theorem cannot stand in for the scaffold.
awk -v proof="$registry.functional" '
  /^theorem / { print; print "  exact " proof; body=1; next }
  /^#noctium_register_/ { body=0 }
  !body { print }
' "$work/scaffold" >"$work/RegistryProof.lean"
lean --root="$work" -o "$work/RegistryProof.olean" "$work/RegistryProof.lean"
proof check RegistryProof "$operation" "$policy" functional "$policy.functionalScaffold" \
  >"$work/checked"
grep -Fx "Checked source functional proof $policy.functionalScaffold" "$work/checked"
grep -Fx "operation: $operation (entrypoint index 0) at $location" "$work/checked"
proof check proofs.EligibilityRegistryPrivacy "$operation" "$policy" privacy "$registry.privacy" \
  >"$work/privacy"
grep -Fx "Checked source privacy proof $registry.privacy" "$work/privacy"
grep -Fx "operation: $operation (entrypoint index 0) at $location" "$work/privacy"
reject wrong_obligation check "$module" "$operation" "$policy" privacy "$registry.functional"
grep -F "Noctium.Verification.PrivacyObligation $policy" "$work/error"
grep -F "$location" "$work/error"
reject proof_scaffold_contract_mismatch scaffold "$module" EscrowVault.release "$policy" functional
reject proof_scaffold_operation_missing scaffold "$module" EligibilityRegistry.release "$policy" functional
echo "Eligibility workbench checked"
