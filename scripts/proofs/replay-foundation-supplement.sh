#!/usr/bin/env bash
# Emit only the checked report on stdout. --cached expects compiled library imports and noctium.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != --cached ) ]]; then
  echo "usage: $0 [--cached]" >&2
  exit 2
fi
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/foundation-supplement.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
{
  if [[ $# -eq 0 ]]; then
    lake build noctium Noctium.Claim Noctium.Compiler Noctium.Frontend Noctium.Verification \
      Noctium.Verification.ScalarNormalization Noctium.Verification.SourceEffects \
      Noctium.Verification.ImpactDecimal Noctium.Verification.ArtifactCertificate \
      Noctium.Verification.BoundedScalarsImpact Noctium.Verification.BoundedScalarsRelation \
      Noctium.Verification.GenericStateExportAudit
  fi
  exporter=$(lake env which leanexport)
  mkdir -p "$scratch/imports/examples" "$scratch/imports/proofs"
  export LEAN_PATH
  LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
  for module in examples/BoundedScalars proofs/BoundedScalars{Verification,Identity,Operation,Reconstruction,ABI,RawABI} \
    examples/PrivateClaim proofs/PrivateClaim{,Verification,History,Lowering,NativeState,ImpactLowering,NativeHistory}; do
    # The pinned native-state dependency predates Lean's current simp linter.
    flags=(-DElab.async=false)
    if [[ "$module" != proofs/PrivateClaimNativeState ]]; then
      flags+=(-DwarningAsError=true)
    fi
    lean "${flags[@]}" -o "$scratch/imports/$module.olean" "$module.lean"
    if [[ "$module" == proofs/PrivateClaimHistory ]]; then
      lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/PrivateClaimHistory.lean
    fi
  done
  target=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
  for contract in PrivateClaim BoundedScalars; do
    .lake/build/bin/noctium compile "examples/$contract.lean" --target "$target" \
      --emit ledger --output "$scratch/$contract"
  done
  for driver in PrivateClaimImpactLowering PrivateClaimNativeHistory; do
    lean -DElab.async=false -DwarningAsError=true --run "scripts/proofs/$driver.lean" "$scratch/PrivateClaim"
  done
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/BoundedScalarsABI.lean \
    "$scratch/BoundedScalars" "$scratch/abi.json"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/BoundedScalarsRawABI.lean "$scratch/raw-abi.json"
  lean -DElab.async=false -DwarningAsError=true \
    -o "$scratch/imports/FoundationSupplementEvidence.olean" \
    scripts/proofs/FoundationSupplementEvidence.lean > "$scratch/report.json"
  python3 -B scripts/proofs/check-foundation-supplement.py "$scratch" "$exporter"
  cmp "$scratch/report.json" docs/development/foundation-supplement.json
} >&2
cat "$scratch/report.json"
