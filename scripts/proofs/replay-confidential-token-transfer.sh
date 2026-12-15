#!/usr/bin/env bash
# Check the source theorem and exercise today's emitted plans in two native histories.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH NOCTIUM_TRANSFER_RESULT
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/token-transfer.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
source scripts/proofs/mint-source-closure.sh proofs.ConfidentialTokenTransferOperation \
  proofs.ConfidentialTokenBurnSupply

cat > "$scratch/Axioms.lean" <<'EOF'
import Lean
import proofs.ConfidentialTokenTransferOperation
import proofs.ConfidentialTokenBurnSupply

open Lean OpenZeppelinPort
open ConfidentialTokenTransferConservation ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenTransferLedger ConfidentialTokenTransferOperation

run_cmd do
  let roots := [
    ``ConfidentialTokenOutputFrame.input_unshadowed,
    ``ConfidentialTokenBurn.burn_prefix_preserves, ``ConfidentialTokenBurn.burn_operations,
    ``ConfidentialTokenBurn.burn_subtract, ``ConfidentialTokenBurn.burn_decreases_supply,
    ``ConfidentialTokenBurn.burn_underflow_no_successor,
    ``transfer_preserves_supply, ``circuit_no_overspend,
    ``transfer_written_ciphertexts, ``transfer_error_no_successor,
    ``successful_memo_source_trace, ``transfer_memo_from_entering,
    ``successful_epoch_source_trace, ``transfer_epoch_from_entering,
    ``registered_sender_key_from_source, ``successful_transfer_conserves_authenticated]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    logInfo m!"{root} axioms: {axioms}"
    for name in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unapproved axiom {name} in {root}"
EOF
isolated_lean --root="$scratch" "$scratch/Axioms.lean"
isolated_lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$scratch/artifacts"
(
  cd "$scratch/artifacts"
  shasum -a 256 OpenZeppelinPort.ConfidentialToken.{transfer,burn}.{zkir,impact.json,witness.control.json}
)

# The full Rust history embeds fixtures relative to the driver at compile time.
# Supply only the fresh artifacts. Share sources and the existing Cargo cache.
runtime="$scratch/runtime"
mkdir -p "$runtime/tests/fixtures/confidential-token"
cp runtime/Cargo.toml runtime/Cargo.lock "$runtime/"
cp runtime/tests/confidential_token.rs "$runtime/tests/token_current.rs"
for part in src web examples vendor; do
  ln -s "$PWD/runtime/$part" "$runtime/$part"
done
ln -s "$scratch/artifacts" "$runtime/tests/fixtures/confidential-token/321"
run_case() {
  local case_name=$1
  shift
  NOCTIUM_TRANSFER_ARTIFACTS="$scratch/artifacts" cargo +1.100.0 test \
    --manifest-path "$runtime/Cargo.toml" --locked --offline \
    --no-default-features --features zkir-321 --test token_current \
    "$case_name" -- --exact "$@" | tee "$scratch/native.log"
  grep -q '^test result: ok\. 1 passed; 0 failed;' "$scratch/native.log"
}
run_case confidential_token_transfer_native_observation --ignored
run_case confidential_token_registration_pending_sweep_and_transfer_use_native_relations
