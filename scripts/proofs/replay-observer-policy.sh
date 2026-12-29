#!/usr/bin/env bash
# Fresh source replay. Keep the evidence stream separate from build logs.
set -euo pipefail
umask 077
case "$#" in
  0) historical=0 ;;
  1)
    [[ $1 == --historical ]] || { echo 'usage: replay-observer-policy.sh [--historical]' >&2; exit 2; }
    historical=1
    ;;
  *) echo 'usage: replay-observer-policy.sh [--historical]' >&2; exit 2 ;;
esac
cd "$(dirname "$0")/../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/observer-policy.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
source scripts/noctium-dev-env.sh
{
source scripts/proofs/mint-source-closure.sh --proof-only \
  proofs.PrivateClaimNativePrivacy proofs.ConfidentialTokenMintNativeRelease \
  proofs.ConfidentialTokenMintChainPrivacy proofs.ConfidentialTokenMintPairRollback \
  proofs.ConfidentialTokenMintNativeObservers proofs.ConfidentialTokenMintSuccessor \
  proofs.PrivateClaimRetryObserver proofs.ConfidentialTokenMintRunFailure
lake build Noctium.Verification.ImpactScheduleComparison Noctium.Witness.HostCasCorrelation \
  Noctium.Backend.Zkir Noctium.Verification.NativeRelationJson Noctium.Verification.GenericStateExportAudit
mkdir -p "$scratch/oleans/contracts"
isolated_lean tests/Disclosure.lean
isolated_lean -DwarningAsError=true scripts/proofs/MintNativeReleaseAxioms.lean
if [[ $historical == 0 ]]; then
  for module in ConfidentialTokenMintActivityPrivacy ConfidentialTokenMintChainTokenEffects \
      ConfidentialTokenMintDustObserver ConfidentialTokenMintCommittedRelease \
      ConfidentialTokenMintCommittedReleasePrivacy; do
    isolated_lean -DElab.async=false -DwarningAsError=true -o "$scratch/oleans/proofs/$module.olean" "proofs/$module.lean"
  done
fi
for module in contracts/GuardedWitness proofs/GuardedWitness{Source,Relation,Impact,Operation,Control,Disclosure} \
    proofs/JournalLifecycle proofs/GuardedWitnessJournal proofs/SDKJournal proofs/SDKRecovery proofs/SDKFinality \
    proofs/SDKReceiptIdentity proofs/SDKPersistence{,Driver,Observer} contracts/WitnessSource \
    proofs/SDKScalar{Policy,Relation,Impact,Bridge,Control,Finality} proofs/SDKCommitRecovery \
    proofs/SDKPairWitness{Policy,Verification,Control,Relation,Impact} \
    proofs/SDKPairArguments{Policy,Verification,Relation,Impact,Bridge,Operation} proofs/SDKPairObservers \
    proofs/SDKScalar{Source,Verification,Operation,Observer} proofs/SDKPairComposition \
    proofs/SDKPairCaller{Policy,Verification,Relation,Impact,Bridge,Operation} proofs/SDKCallerObservers; do
  isolated_lean -o "$scratch/oleans/$module.olean" "$module.lean"
done
isolated_lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/ConfidentialTokenMintNativeObservers.lean
isolated_lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/ConfidentialTokenMintSuccessor.lean
isolated_lean -DwarningAsError=true --run scripts/proofs/SDKPersistenceDriver.lean > "$scratch/driver.tsv"
# Feed the observer controls one fresh production emission. No wallet or network is needed.
isolated_lean --run Main.lean compile contracts/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --emit control --output "$scratch/controls"
for driver in SDKCommitRecovery SDKPairObservers SDKScalarControl SDKCallerObservers; do
  isolated_lean -DwarningAsError=true --run "scripts/proofs/$driver.lean" "$scratch/controls"
done
isolated_lean --run Main.lean compile examples/PrivateClaim.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$scratch/private-claim"
isolated_lean -DElab.async=false -DwarningAsError=true --run \
  scripts/proofs/PrivateClaimNativeHistory.lean "$scratch/private-claim"
isolated_lean -DwarningAsError=true -o "$scratch/oleans/proofs/ObserverPolicy.olean" proofs/ObserverPolicy.lean
isolated_lean -DwarningAsError=true -o "$scratch/oleans/ObserverEvidence.olean" scripts/proofs/ObserverEvidence.lean > "$scratch/report.json"
export LEAN_PATH
LEAN_PATH="$scratch/oleans:$base_lean_path"
python3 -B tests/test_observer_policy.py "$scratch/oleans" "$scratch/report.json"
exporter=$(lake env which leanexport)
if [[ $historical == 1 ]]; then
  python3 -B scripts/proofs/check-observer-export.py "$scratch" "$exporter"
else
  isolated_lean -DwarningAsError=true -o "$scratch/oleans/ObserverCurrentEvidence.olean" \
    scripts/proofs/ObserverCurrentEvidence.lean > "$scratch/report.json"
  python3 -B scripts/proofs/check-observer-export.py "$scratch" "$exporter" --current
  replay_mint_supplement() {
    local module=$1 stem=$2
    mkdir "$scratch/$stem"
    isolated_lean -DwarningAsError=true -o "$scratch/oleans/$module.olean" \
      "scripts/proofs/$module.lean" > "$scratch/$stem/report.json"
    python3 -B "scripts/proofs/check-$stem-evidence.py" "$scratch/$stem" "$exporter"
  }
  replay_mint_supplement MintDustEvidence mint-dust
  isolated_lean -DElab.async=false -DwarningAsError=true \
    -o "$scratch/oleans/proofs/ConfidentialTokenMintRefusalObserver.olean" \
    proofs/ConfidentialTokenMintRefusalObserver.lean
  replay_mint_supplement MintMembershipEvidence mint-membership
  isolated_lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/MintCommittedReleaseControls.lean
  replay_mint_supplement MintCommittedReleaseEvidence mint-committed-release
fi
} >&2
cat "$scratch/report.json"
