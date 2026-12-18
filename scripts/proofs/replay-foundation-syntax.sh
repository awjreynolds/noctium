#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/foundation-syntax.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
unset LEAN_PATH LEAN_SRC_PATH
lake build Noctium.Frontend Noctium.Claim Noctium.Verification \
  Noctium.Verification.ScalarNormalization Noctium.Verification.SourceEffects \
  Noctium.Verification.GenericStateExportAudit
exporter=$(lake env which leanexport)
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
mkdir -p "$scratch"/{scripts/proofs,examples,proofs}
lean -DwarningAsError=true -o "$scratch/scripts/proofs/FoundationSourceSyntax.olean" \
  scripts/proofs/FoundationSourceSyntax.lean
lean -DwarningAsError=true scripts/proofs/CheckFoundationSourceSyntax.lean
for module in examples/PrivateClaim proofs/PrivateClaim proofs/PrivateClaimVerification \
              proofs/PrivateClaimElaboration examples/BoundedScalars \
              proofs/BoundedScalarsVerification proofs/BoundedScalarsElaboration; do
  lean -DElab.async=false -o "$scratch/$module.olean" "$module.lean"
done
lean -DElab.async=false -DwarningAsError=true -o "$scratch/proofs/FoundationSourceBridge.olean" \
  proofs/FoundationSourceBridge.lean

lean -DElab.async=false -DwarningAsError=true -o "$scratch/proofs/FoundationSourceExecution.olean" \
  proofs/FoundationSourceExecution.lean

# Include the string conversion definitions needed to reduce literal comparisons.
# The proof export and standard library model have independent review pins.
module=proofs.FoundationSourceBridge
axioms=(propext Classical.choice Quot.sound)
"$exporter" "$module" -- "${axioms[@]}" String.toList > "$scratch/model.ndjson"
"$exporter" "$module" -- Noctium.FoundationSourceBridge.bounded \
  Noctium.FoundationSourceBridge.claim "${axioms[@]}" > "$scratch/proofs.ndjson"
"$exporter" proofs.FoundationSourceExecution -- \
  Noctium.FoundationSourceExecution.{bounded_execution,bounded_decision,claim_execution,claim_decision,crossed_entrypoints} \
  "${axioms[@]}" > "$scratch/execution.ndjson"
check_exports() {
  (cd "$scratch" && shasum -a 256 -c <<'PINS'
f3bda6257891bdf62f7375d4113371ef3994d8c3b78fa8d660b0b91b9eecbf9b  model.ndjson
79dbeb98ec492550f475e920a405c18373785c37980da780f6d9353ceacf6f16  proofs.ndjson
930a7b41089585cdf653b558b26ce82f481044f1a696afd937badcf8b8bc7615  execution.ndjson
PINS
  )
}
audit_elaboration() {
  lean -DwarningAsError=true --run scripts/proofs/AuditFoundationElaboration.lean "$@"
}
expect_refusal() {
  local expected=$1
  shift
  if audit_elaboration "$@" > "$scratch/refused.out" 2> "$scratch/refused.err"; then
    printf 'Expected Foundation audit refusal: %s\n' "$expected" >&2
    return 1
  fi
  if [[ -s "$scratch/refused.out" ]] ||
      ! cmp -s "$scratch/refused.err" - <<<"uncaught exception: $expected"; then
    printf 'Unexpected Foundation audit response. Expected %s\n' "$expected" >&2
    cat "$scratch/refused.err" >&2
    return 1
  fi
}

model="$scratch/model.ndjson"
proofs="$scratch/proofs.ndjson"
check_exports
audit_elaboration source-bridge "$model" "$proofs" > "$scratch/checked.json"
cmp docs/development/foundation-source-bridge.json "$scratch/checked.json"

audit_elaboration source-execution "$model" "$scratch/execution.ndjson" > "$scratch/execution.json"
cmp docs/development/foundation-source-execution.json "$scratch/execution.json"
expect_refusal 'missing_proof: Noctium.FoundationSourceExecution.bounded_execution' \
  source-execution "$model" "$proofs"

# Each refusal uses the same exports as the checked run.
expect_refusal 'missing_proof: Noctium.FoundationSourceBridge.bounded' source-bridge "$model" "$model"
expect_refusal 'missing_trusted_model_root: Noctium.Verification.FunctionalObligation' \
  BoundedScalars.apply "$model" "$proofs"
expect_refusal 'missing_trusted_model_root: String.toList' source-bridge "$proofs" "$proofs"
check_exports
cat "$scratch/checked.json"
