#!/usr/bin/env bash
set -euo pipefail
kernel=0
if [[ ${1:-} == --kernel ]]; then
  kernel=1
  shift
fi
if [[ $# -gt 1 || ( $# == 1 && ( $1 != /* || -e $1 || ! -d $(dirname "$1") ) ) ]]; then
  echo "usage: $0 [--kernel] [/absolute/path/to/new-rows.jsonl]" >&2
  exit 2
fi
kept_rows=${1:-}
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/effect-calls.XXXXXXXX")
trap 'rm -rf -- "${scratch:?}"' EXIT
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
profile_sha=3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871
echo "$profile_sha  $profile" | shasum -a 256 --check --quiet

inventory=()
while IFS= read -r module; do inventory+=("$module"); done \
  < <(sed -n 's/^import //p' tests/CompositionInventory.lean
    sed -n 's/^import \(Noctium.*\)/\1/p' examples/Owned/Proof.lean)
lake build noctium \
  Noctium.Verification.HelperShipped Noctium.Verification.EntryTactic "${inventory[@]}" >&2
emit() {
  local source_file=$1 output=$2
  lake env lean --run NoctiumMain.lean compile "$source_file" --target "$profile" \
    --emit ledger --emit witness --output "$scratch/$output" >&2
}
# The expression rules come from the token proofs, and one of those reads the token artifacts.
emit examples/openzeppelin/ConfidentialToken.lean token
export NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR="$scratch/token"
export NOCTIUM_PROOF_JOBS=${NOCTIUM_PROOF_JOBS-3}
# shellcheck source=scripts/proofs/mint-source-closure.sh
source scripts/proofs/mint-source-closure.sh --proof-only proofs.EffectCallKernel proofs.ZkirMeaningAgreement \
  examples.StandardEvents examples.Owned.Contract >&2

mkdir -p "$scratch/oleans/tests" "$scratch/oleans/contracts" "$scratch/artifacts"
contracts=(tests/EffectCallOrder contracts/EffectCallCases contracts/EffectCallLedger contracts/EffectCallLists
  contracts/EffectCallReads contracts/EffectCallRecords contracts/EventAssertionRollback
  contracts/Issue43MapMembership contracts/NativeBlockTime contracts/NativeContractAddress contracts/NativeSet
  contracts/NestedMapSize tests/ZeroWidthSet contracts/HelperLowering contracts/NativeHelperBranches)
for module in "${contracts[@]}" proofs/EffectCalls proofs/HelperCalls proofs/BooleanCalls; do
  isolated_lean -D Elab.async=false -D warningAsError=true \
    -o "$scratch/oleans/$module.olean" "$module.lean" >&2
done
isolated_lean -D warningAsError=true --root=examples/Owned -o "$scratch/oleans/Contract.olean" \
  examples/Owned/Contract.lean >&2
isolated_lean -D warningAsError=true -o "$scratch/oleans/Proof.olean" \
  examples/Owned/Proof.lean >&2
isolated_lean -D warningAsError=true -o "$scratch/oleans/OwnedAccounting.olean" \
  scripts/proofs/OwnedAccounting.lean >&2
# No rewrite option appears here, so the files are what a user gets.
for module in "${contracts[@]}" examples/StandardEvents examples/Owned/Contract; do
  emit "$module.lean" "$(basename "$module")"
  find "$scratch/$(basename "$module")" \( -name '*.zkir' -o -name '*.impact.json' \) \
    -exec cp {} "$scratch/artifacts/" \;
done
isolated_lean -D warningAsError=true --run scripts/proofs/OwnedReplay.lean "$scratch/artifacts"
isolated_lean -D warningAsError=true tests/ZkirConstraints.lean
EFFECT_CALL_ARTIFACTS="$scratch/artifacts" isolated_lean -D warningAsError=true \
  scripts/proofs/OwnedCalls.lean
if [[ $kernel == 1 ]]; then
  EFFECT_CALL_ARTIFACTS="$scratch/artifacts" isolated_lean -D warningAsError=true \
    scripts/proofs/OwnedKernel.lean
else
  echo "NOT RUN: the kernel evaluation of the Owned files. Pass --kernel to run it." >&2
fi
EFFECT_CALL_ARTIFACTS="$scratch/artifacts" isolated_lean -D Elab.async=false \
  -D warningAsError=true scripts/proofs/EffectCallReplay.lean
EFFECT_CALL_ARTIFACTS="$scratch/artifacts" isolated_lean -D Elab.async=false \
  -D warningAsError=true scripts/proofs/EffectCallPlanReplay.lean

# Judge every admitted effect row of the composition inventory with the same check.
isolated_lean -D Elab.async=false -D warningAsError=true \
  -o "$scratch/oleans/tests/CompositionInventory.olean" tests/CompositionInventory.lean >&2
EFFECT_CALL_ROWS="$scratch/rows.jsonl" LEAN_NUM_THREADS=$NOCTIUM_PROOF_JOBS isolated_lean \
  -D warningAsError=true tests/EffectCallInventory.lean >&2
unset LEAN_PATH
if [[ -n $kept_rows ]]; then
  cp "$scratch/rows.jsonl" "$kept_rows"
fi
python3 -B scripts/check-compositions.py --effect-calls "$scratch/rows.jsonl"
cargo run --locked --manifest-path runtime/Cargo.toml --example effect_rows > "$scratch/zkir-cases"
[[ $(wc -l < "$scratch/zkir-cases") -eq 2202 ]]
isolated_lean --run scripts/proofs/CompareEffectRows.lean "$scratch/zkir-cases"
cargo run --locked --manifest-path runtime/Cargo.toml --example effect_machine -- --sizes > "$scratch/vm-sizes"
isolated_lean --run scripts/proofs/CompareEffectMachine.lean --sizes "$scratch/vm-sizes"
cargo run --locked --manifest-path runtime/Cargo.toml --example effect_machine -- --boundaries > "$scratch/vm-bounds"
[[ $(wc -l < "$scratch/vm-bounds") -eq 386 ]]
isolated_lean --run scripts/proofs/CompareEffectMachine.lean "$scratch/vm-bounds"
cargo run --locked --manifest-path runtime/Cargo.toml --example effect_machine -- --forms > "$scratch/vm-forms"
[[ $(wc -l < "$scratch/vm-forms") -eq 52 ]]
isolated_lean --run scripts/proofs/CompareEffectMachine.lean "$scratch/vm-forms"
cargo run --locked --manifest-path runtime/Cargo.toml --example effect_machine > "$scratch/vm-cases"
[[ $(wc -l < "$scratch/vm-cases") -eq 360006 ]]
isolated_lean --run scripts/proofs/CompareEffectMachine.lean "$scratch/vm-cases"
