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
    proofs/SDKReceiptIdentity proofs/SDKPersistence{,Driver,Observer} tests/WitnessSource \
    proofs/SDKScalar{Policy,Relation,Impact,Bridge,Control,Finality}; do
  isolated_lean -o "$scratch/oleans/$module.olean" "$module.lean"
done
isolated_lean -DwarningAsError=true --run scripts/proofs/SDKPersistenceDriver.lean > "$scratch/driver.tsv"
isolated_lean -DwarningAsError=true -o "$scratch/oleans/proofs/ObserverPolicy.olean" proofs/ObserverPolicy.lean
isolated_lean -DwarningAsError=true scripts/proofs/ObserverEvidence.lean > "$scratch/report.json"
} >&2

python3 -B - "$scratch/report.json" "$scratch/driver.tsv" <<'PYTHON'
import hashlib
from pathlib import Path
import sys

traces = hashlib.sha256(Path(sys.argv[2]).read_bytes()).hexdigest()
if traces != "266c95b034c3f09d25941fe45e30bc6e2cf2271c59f1da31ff694a4ca32626c9":
    raise SystemExit(f"Persistence schedules changed ({traces}). Review replies and observed outcomes.")
data = Path(sys.argv[1]).read_bytes()
actual = hashlib.sha256(data).hexdigest()
if actual != "f28993845ea37f4f3495bb0bbf77bc8775e9a6064b1ed93558c00b4b2a27c2f5":
    raise SystemExit(f"Observer report changed ({actual}). Review channels, propositions and axioms.")
sys.stdout.buffer.write(data)
PYTHON
