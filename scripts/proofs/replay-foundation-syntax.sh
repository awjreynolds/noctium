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

# Include the string conversion definitions needed to reduce literal comparisons.
# The proof export and standard library model have independent review pins.
module=proofs.FoundationSourceBridge
axioms=(propext Classical.choice Quot.sound)
"$exporter" "$module" -- "${axioms[@]}" String.toList > "$scratch/model.ndjson"
"$exporter" "$module" -- Noctium.FoundationSourceBridge.bounded \
  Noctium.FoundationSourceBridge.claim "${axioms[@]}" > "$scratch/proofs.ndjson"
check_exports() {
  (cd "$scratch" && shasum -a 256 -c <<'PINS'
f3bda6257891bdf62f7375d4113371ef3994d8c3b78fa8d660b0b91b9eecbf9b  model.ndjson
79dbeb98ec492550f475e920a405c18373785c37980da780f6d9353ceacf6f16  proofs.ndjson
PINS
  )
}
check_exports
lean -DwarningAsError=true --run scripts/proofs/AuditFoundationElaboration.lean \
  source-bridge "$scratch/model.ndjson" "$scratch/proofs.ndjson" > "$scratch/checked.json"
check_exports
cmp docs/development/foundation-source-bridge.json "$scratch/checked.json"
cat "$scratch/checked.json"
