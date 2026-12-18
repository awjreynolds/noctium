#!/usr/bin/env bash
# Prerequisites: lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Verification Noctium.Verification.SourceEffects
set -euo pipefail
cd "$(dirname "$0")/../.."

mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/eligibility-escrow-authoring.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work"/{examples,proofs}
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"

for module in examples/EligibilityEscrow proofs/EligibilityEscrow proofs/EligibilityEscrowVerification; do
  lean -o "$work/$module.olean" "$module.lean"
done

module=proofs.EligibilityEscrowVerification
operation=EligibilityEscrow.release
proof=Noctium.EligibilityEscrowVerification
policy=$proof.policy
check_proof() {
  lean --run NoctiumMain.lean proof check "$module" "$operation" "$@"
}

for role in functional privacy; do
  check_proof "$policy" "$role" "$proof.$role" >"$work/checked"
  grep -Fx "Checked source $role proof $proof.$role" "$work/checked"
  grep -Fx "operation: $operation (entrypoint index 0) at examples/EligibilityEscrow.lean:21:3" "$work/checked"
done

reject_policy() {
  local rejected_policy=$1 role=$2
  if check_proof "$proof.$rejected_policy" "$role" "$proof.$role" \
      >"$work/rejected" 2>"$work/error"; then
    echo "unexpected acceptance of $rejected_policy" >&2
    exit 1
  fi
  grep -F "wrong_obligation" "$work/error"
}

reject_policy credentialOnlyPolicy functional
reject_policy allOutcomesPolicy privacy
