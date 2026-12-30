#!/usr/bin/env bash
# Prerequisites: lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Claim Noctium.Verification
set -euo pipefail
cd "$(dirname "$0")/.."
source tests/refused.sh
case "$#" in
  0) cli=(lean --run NoctiumMain.lean) ;;
  1) cli=("$1") ;;
  *) echo "usage: bash tests/proof-workbench.sh [noctium-executable]" >&2; exit 2 ;;
esac
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/proof-workbench.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work"/{examples/openzeppelin,proofs,contracts,tests}
export LEAN_PATH="$work:${LEAN_PATH:-$(lake env printenv LEAN_PATH)}"

# Build the selected source modules once. The CLI consumes their oleans.
for file in examples/PrivateClaim proofs/PrivateClaim proofs/PrivateClaimVerification \
    examples/openzeppelin/ConfidentialToken proofs/ConfidentialTokenTotalSupply contracts/Verification tests/Verification; do
  lean -o "$work/$file.olean" "$file.lean"
done

proof() { "${cli[@]}" proof "$@"; }
reject() {
  local reason=$1
  shift
  refused "$work/out" "$work/error" proof "$@"
  test ! -s "$work/out"
  grep -F "$reason" "$work/error"
}

for command in check scaffold; do
  for flag in -h --help; do
    proof "$command" "$flag" >"$work/out" 2>"$work/error"
    test ! -s "$work/error"
    grep -F "noctium proof $command" "$work/out"
  done
done

claim=Noctium.PrivateClaimVerification
token=OpenZeppelinPort.ConfidentialTokenTotalSupply
claimArgs=(proofs.PrivateClaimVerification PrivateClaim.claim "$claim.policy")
tokenArgs=(proofs.ConfidentialTokenTotalSupply OpenZeppelinPort.ConfidentialToken.totalSupply "$token.policy")

proof check proofs.PrivateClaimVerification _root_.PrivateClaim.claim "_root_.$claim.policy" \
  functional "_root_.$claim.functional" |
  grep -Fx "Checked source functional proof $claim.functional"

# The generated text must elaborate as ordinary Lean once only the proof
# body is filled. Reuse an existing proof without changing the statement.
proof scaffold "${claimArgs[@]}" functional >"$work/claim"
grep -F 'examples/PrivateClaim.lean:36:3' "$work/claim"
grep -F "theorem $claim.policy.functionalScaffold : Noctium.Verification.FunctionalObligation $claim.policy := by" "$work/claim"
grep -F 'hInvariant hPrecondition hRun' "$work/claim"
awk -v proof="$claim.functional" '
  /^theorem / { print; print "  exact " proof; body=1; next }
  /^#noctium_register_/ { body=0 }
  !body { print }
' "$work/claim" > "$work/ClaimProof.lean"
lean --root="$work" -o "$work/ClaimProof.olean" "$work/ClaimProof.lean"
proof check ClaimProof PrivateClaim.claim "$claim.policy" functional "$claim.policy.functionalScaffold" |
  grep -F 'Checked source functional proof'

# Legal keyword identifiers must survive the generated import and proof.
cat > "$work/by.lean" <<'EOF'
import proofs.PrivateClaimVerification

def «by» : Noctium.Verification.AuditPolicy := Noctium.PrivateClaimVerification.policy
EOF
lean --root="$work" -o "$work/by.olean" "$work/by.lean"
proof scaffold by PrivateClaim.claim by functional >"$work/keyword-claim"
awk -v proof="$claim.functional" '
  /^theorem / { print; print "  exact " proof; body=1; next }
  /^#noctium_register_/ { body=0 }
  !body { print }
' "$work/keyword-claim" > "$work/KeywordClaimProof.lean"
lean --root="$work" -o "$work/KeywordClaimProof.olean" "$work/KeywordClaimProof.lean"
proof check KeywordClaimProof PrivateClaim.claim by functional by.functionalScaffold |
  grep -F 'Checked source functional proof'

proof scaffold "${tokenArgs[@]}" privacy >"$work/token"
grep -F 'examples/openzeppelin/ConfidentialToken.lean:767:3' "$work/token"
grep -F 'hPublicEquivalent hReleaseAgreement hScope' "$work/token"
grep -F "#noctium_register_privacy $token.policy.privacyScaffold for $token.policy" "$work/token"
proof check "${tokenArgs[@]}" privacy "$token.privacy" | grep -F 'Checked source privacy proof'
proof check "${tokenArgs[@]}" privacy "_root_.$token.privacy" |
  grep -Fx "Checked source privacy proof $token.privacy"
reject "wrong_obligation: submitted proof '$token.privacy'" check "${tokenArgs[@]}" \
  functional "_root_.$token.privacy"
grep -F "Noctium.Verification.PrivacyObligation $token.policy" "$work/error"
grep -F "Noctium.Verification.FunctionalObligation $token.policy" "$work/error"
grep -F 'operation source location: examples/openzeppelin/ConfidentialToken.lean:767:3' "$work/error"

reject wrong_obligation check "${claimArgs[@]}" privacy "$claim.functional"
grep -F 'examples/PrivateClaim.lean:36:3' "$work/error"
grep -F "Noctium.Verification.PrivacyObligation $claim.policy" "$work/error"

# The CLI can evaluate an opaque selector even when kernel reduction cannot
# compute the source span from the policy.
cat > "$work/OpaqueClaimPolicy.lean" <<'EOF'
import proofs.PrivateClaimVerification

opaque claimIndex : Fin PrivateClaim.entrypoints.length := ⟨0, by decide⟩

def claimPolicy : Noctium.Verification.AuditPolicy :=
  { Noctium.PrivateClaimVerification.policy with
    subject := { Noctium.PrivateClaimVerification.policy.subject with entrypoint := claimIndex } }
EOF
lean --root="$work" -o "$work/OpaqueClaimPolicy.olean" "$work/OpaqueClaimPolicy.lean"
reject "wrong_obligation: submitted proof '$claim.functional'" check OpaqueClaimPolicy \
  PrivateClaim.claim claimPolicy privacy "$claim.functional"
grep -F 'expected privacy proposition:' "$work/error"
grep -F 'Noctium.Verification.PrivacyObligation claimPolicy' "$work/error"
grep -F 'contract/operation: PrivateClaim.claim' "$work/error"
grep -F 'operation source location: examples/PrivateClaim.lean:36:3' "$work/error"

reject unknown_proof check "${tokenArgs[@]}" functional "$token.missing"
grep -F 'examples/openzeppelin/ConfidentialToken.lean:767:3' "$work/error"
grep -F "Noctium.Verification.FunctionalObligation $token.policy" "$work/error"
reject proof_scaffold_policy_entrypoint_mismatch scaffold proofs.ConfidentialTokenTotalSupply \
  OpenZeppelinPort.ConfidentialToken.mint "$token.policy" privacy
grep -F 'requested OpenZeppelinPort.ConfidentialToken.mint (entrypoint index ' "$work/error"
grep -F 'policy target: OpenZeppelinPort.ConfidentialToken.totalSupply (entrypoint index ' "$work/error"
grep -F 'examples/openzeppelin/ConfidentialToken.lean:767:3' "$work/error"
reject 'proof_scaffold_operation_missing: PrivateClaim.missing' check proofs.PrivateClaimVerification \
  PrivateClaim.missing "$claim.policy" functional "$claim.functional"
grep -F 'policy target: PrivateClaim.claim (entrypoint index 0) at examples/PrivateClaim.lean:36:3' "$work/error"
reject wrong_obligation check tests.Verification VerificationFixture.contract.run \
  VerificationFixture.wrongSpecPolicy functional VerificationFixture.functional
reject forbidden_axiom check tests.Verification VerificationFixture.contract.run \
  VerificationFixture.policy functional VerificationFixture.fromUserAxiom
reject 'qualified Lean identifier' scaffold proofs..PrivateClaimVerification PrivateClaim.claim \
  "$claim.policy" functional
reject 'qualified Lean identifier' check "${claimArgs[@]}" functional $'Proof\n#check True'
python3 -B tests/test_first_states_lean.py
python3 -B scripts/check-first-states.py --lean
echo "Proof workbench checked"
