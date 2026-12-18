#!/usr/bin/env bash
# Fresh source replay. Keep the evidence stream separate from build logs.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/observer-policy.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
source scripts/noctium-dev-env.sh
{
source scripts/proofs/mint-source-closure.sh --proof-only \
  proofs.PrivateClaimNativePrivacy proofs.ConfidentialTokenMintNativeRelease \
  proofs.ConfidentialTokenMintChainPrivacy proofs.ConfidentialTokenMintPairRollback
lake build Noctium.Verification.ImpactScheduleComparison Noctium.Witness.HostCasCorrelation \
  Noctium.Backend.Zkir Noctium.Verification.NativeRelationJson Noctium.Verification
mkdir -p "$scratch/oleans/tests"
isolated_lean tests/Disclosure.lean
for module in tests/GuardedWitness proofs/GuardedWitness{Source,Relation,Impact,Operation,Control,Disclosure} \
    proofs/JournalLifecycle proofs/GuardedWitnessJournal proofs/SDKJournal proofs/SDKRecovery proofs/SDKFinality \
    proofs/SDKReceiptIdentity proofs/SDKPersistence tests/WitnessSource \
    proofs/SDKScalar{Policy,Relation,Impact,Bridge,Control,Finality}; do
  isolated_lean -o "$scratch/oleans/$module.olean" "$module.lean"
done
isolated_lean -DwarningAsError=true -o "$scratch/oleans/proofs/ObserverPolicy.olean" proofs/ObserverPolicy.lean
isolated_lean -DwarningAsError=true scripts/proofs/ObserverEvidence.lean > "$scratch/report.json"
} >&2

python3 -B - "$scratch/report.json" <<'PYTHON'
import hashlib
from pathlib import Path
import sys

data = Path(sys.argv[1]).read_bytes()
actual = hashlib.sha256(data).hexdigest()
if actual != "1a675fbbec492c4830774a8a03ee8a623cdbc2effee3d4ab0c40515f2032b197":
    raise SystemExit(f"Observer report changed ({actual}). Review channels, propositions and axioms.")
sys.stdout.buffer.write(data)
PYTHON
