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
    proofs/SDKScalar{Policy,Relation,Impact,Bridge,Control,Finality} proofs/SDKCommitRecovery \
    proofs/SDKPairWitness{Policy,Verification,Control,Relation,Impact} \
    proofs/SDKPairArguments{Policy,Verification,Relation,Impact,Bridge,Operation} proofs/SDKPairObservers; do
  isolated_lean -o "$scratch/oleans/$module.olean" "$module.lean"
done
isolated_lean -DwarningAsError=true --run scripts/proofs/SDKPersistenceDriver.lean > "$scratch/driver.tsv"
# Feed both observer controls one fresh production emission. No wallet or network is needed.
isolated_lean --run Main.lean compile tests/WitnessSource.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --emit control --output "$scratch/controls"
for driver in SDKCommitRecovery SDKPairObservers; do
  isolated_lean -DwarningAsError=true --run "scripts/proofs/$driver.lean" "$scratch/controls"
done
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
if actual != "24d9dd74bd2faf9e0442bbd9c0e9118eefdc4d3d087e68cabaf9783cdd86e18a":
    raise SystemExit(f"Observer report changed ({actual}). Review channels, propositions and axioms.")
sys.stdout.buffer.write(data)
PYTHON
