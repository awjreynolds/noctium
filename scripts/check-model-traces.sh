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

compile_imports() {
  local module file
  while IFS= read -r module; do
    file=${module//.//}
    [[ ! -e $work/imports/$file.olean ]] || continue
    compile_imports "$file.lean"
    mkdir -p "$(dirname "$work/imports/$file")"
    lean -DElab.async=false -DwarningAsError=true -o "$work/imports/$file.olean" "$file.lean"
  done < <(sed -nE 's/^import ((proofs|contracts)\..*)/\1/p' "$1")
}

trace() {
  compile_imports "scripts/proofs/$1.lean"
  lean -DElab.async=false -DwarningAsError=true --run "scripts/proofs/$1.lean" >"$work/$1"
  test -s "$work/$1"
}

for model in SDKRecoveryRead SDKRecoveryCallbacks SDKPendingProgress SDKTransactionSurface SDKPairABI; do
  trace "$model"
done
bash sdk/typescript/test/recovery-read.sh "$work/SDKRecoveryRead"
bash sdk/typescript/test/recovery-callbacks.sh "$work/SDKRecoveryCallbacks"
bash sdk/typescript/test/pending-progress.sh "$work/SDKPendingProgress"
bash sdk/typescript/test/transaction-surface.sh "$work/SDKTransactionSurface"
bash sdk/typescript/test/pair-abi.sh "$work/first" "$work/SDKPairABI"
echo 'PASS the TypeScript client follows five Lean traces'
