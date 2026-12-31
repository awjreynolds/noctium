#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/model-traces.XXXXXXXX")
trap 'rm -rf "${work:?}"' EXIT
.lake/build/bin/noctium compile contracts/WitnessSource.lean --output "$work/first" \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --emit control --bindings typescript
LEAN_PATH="$work/imports:$(lake env printenv LEAN_PATH)"
export LEAN_PATH

mkdir -p "$work/imports/contracts" "$work/imports/proofs"
for module in proofs/SDK{Recovery,RecoveryRead,RecoveryCallbacks,Persistence,PersistenceDriver} \
  proofs/SDK{PersistenceObserver,Journal,Finality,ReceiptIdentity} contracts/WitnessSource \
  proofs/SDKScalar{Policy,Relation,Impact,Bridge,Control,Finality} \
  proofs/SDK{CommitRecovery,CompetingAttempts,TransactionSurface,PendingProgress} \
  proofs/SDKScalar{Source,Verification,Operation,Reconstruction,ABI} \
  proofs/SDKPair{Witness,Arguments}{Policy,Verification,Elaboration,Relation,Impact} \
  proofs/SDKPairArguments{Bridge,Operation} proofs/SDKPairWitness{Bridge,Operation,Reconstruction} \
  proofs/SDKPairArguments{Reconstruction,Frame} proofs/SDKPairABI; do
  lean -DElab.async=false -DwarningAsError=true -o "$work/imports/$module.olean" "$module.lean"
done
for model in SDKRecoveryRead SDKRecoveryCallbacks SDKPendingProgress SDKTransactionSurface SDKPairABI; do
  lean -DElab.async=false -DwarningAsError=true --run "scripts/proofs/$model.lean" >"$work/$model"
  test -s "$work/$model"
done
bash sdk/typescript/test/recovery-read.sh "$work/SDKRecoveryRead"
bash sdk/typescript/test/recovery-callbacks.sh "$work/SDKRecoveryCallbacks"
bash sdk/typescript/test/pending-progress.sh "$work/SDKPendingProgress"
bash sdk/typescript/test/transaction-surface.sh "$work/SDKTransactionSurface"
bash sdk/typescript/test/pair-abi.sh "$work/first" "$work/SDKPairABI"
echo 'PASS the TypeScript client follows five Lean traces'
