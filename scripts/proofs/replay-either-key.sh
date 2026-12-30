#!/usr/bin/env bash
set -euo pipefail
kernel=0
record=()
if [[ ${1:-} == --kernel ]]; then
  kernel=1
  shift
  if [[ ${1:-} == --record ]]; then
    record=(--record)
    shift
  fi
fi
if [[ $# != 0 ]]; then
  echo "usage: $0 [--kernel [--record]]" >&2
  exit 2
fi
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH EITHER_KEY_PRINT
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/either-key.XXXXXXXX")
trap 'rm -rf -- "${scratch:?}"' EXIT
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
if [[ -z ${MIDNIGHT_PP:-} ]]; then
  export MIDNIGHT_PP=$NOCTIUM_CHECKOUT/build/verified-params
  python3 -B scripts/proving_parameters.py --fetch "$MIDNIGHT_PP" >&2
fi

lake build noctium Noctium.Verification.HelperShipped \
  Noctium.Verification.EntryTactic Noctium.Verification.EntryAcceptTactic >&2
export LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1 NOCTIUM_PROOF_JOBS=4 CARGO_BUILD_JOBS=4

finished() {
  local job failed=0
  for job in "$@"; do wait "$job" || failed=1; done
  return "$failed"
}
four_at_a_time() {
  local action=$1 item
  local jobs=()
  shift
  for item in "$@"; do
    "$action" "$item" &
    jobs+=("$!")
    if [[ ${#jobs[@]} == 4 ]]; then
      finished "${jobs[@]}" || return 1
      jobs=()
    fi
  done
  if [[ ${#jobs[@]} != 0 ]]; then finished "${jobs[@]}" || return 1; fi
}
emit() {
  local output=${2:-$(basename "$1" .lean)}
  lake env lean --run NoctiumMain.lean compile "$1" --target "$profile" \
    --emit ledger --emit witness --output "$scratch/$output" >&2
}
module() {
  mkdir -p "$scratch/oleans/$(dirname "$1")"
  isolated_lean -D warningAsError=true -o "$scratch/oleans/${1%.lean}.olean" "$1"
}
check() { isolated_lean -D warningAsError=true "$1"; }

four_at_a_time emit examples/openzeppelin/ConfidentialToken.lean examples/EitherKey/Contract.lean \
  tests/EitherKey/Leak.lean tests/EitherKey/Control.lean
emit tests/EitherKeyBlind/Contract.lean Blind
emit tests/SlotTrace/Contract.lean Parcel
export NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR="$scratch/ConfidentialToken"
# shellcheck source=scripts/proofs/mint-source-closure.sh
source scripts/proofs/mint-source-closure.sh --proof-only proofs.EitherKeyBytes \
  proofs.EitherKeySource proofs.EffectCallDecides proofs.EffectCallFlat proofs.SlotTrace >&2
python3 -B scripts/proofs/write-either-key-bytes.py "$scratch/Contract/EitherKey.stop.zkir" --check
python3 -B scripts/proofs/write-either-key-bytes.py "$scratch/Blind/EmergencyStop.stop.zkir" --check --blind
python3 -B scripts/proofs/write-either-key-bytes.py \
  "$scratch/Parcel/ParcelTally.unloadPair.zkir" --check --counter
four_at_a_time module tests/EitherKeyBlind/Contract.lean tests/EitherKeyBlind/BytesFront.lean \
  tests/EitherKeyBlind/BytesBack.lean
module tests/EitherKeyBlind/Bytes.lean
module tests/EitherKeyBlind/Source.lean
four_at_a_time module tests/EitherKey/Leak.lean tests/EitherKey/Control.lean \
  tests/EitherKey/Attempt.lean tests/EitherKey/OnlyA.lean tests/EitherKey/Repeat.lean
module tests/EitherKey/NoCaller.lean
module tests/EitherKey/Literals.lean
export EITHER_KEY_FIELDS="$scratch/fields.json" EITHER_KEY_BOTH="$scratch/both.zkir"
module tests/EitherKey/SourcePairs.lean
module tests/EitherKey/EarlierRules.lean
if [[ ${#record[@]} != 0 ]]; then
  EITHER_KEY_PRINT=1 check tests/EitherKeyRules.lean >"$scratch/vocabulary.txt"
  cp "$scratch/vocabulary.txt" tests/either-key-vocabulary.txt
fi
four_at_a_time check tests/EitherKeyRules.lean tests/EitherKey/SourceRule.lean \
  tests/EitherKey/SourceCheats.lean tests/EitherKey/Fields.lean
if [[ $kernel == 1 ]]; then
  module proofs/EitherKeyKernel.lean
  module proofs/EitherKeyView.lean
  four_at_a_time module proofs/EitherKeyCircuit.lean proofs/EitherKeyReader.lean
  module proofs/EitherKeyProof.lean
  LEAN_PATH="$scratch/oleans:$base_lean_path" \
    python3 -B scripts/proofs/check-either-key-second-kernel.py "${record[@]+"${record[@]}"}"
  module tests/EitherKeyBlind/Kernel.lean
  module tests/EitherKeyBlind/View.lean
  check tests/EitherKeyBlind/Proof.lean
  module tests/EitherKey/Refusals.lean
  module tests/EitherKey/ControlKernel.lean
  module tests/EitherKey/ControlRules.lean
  module tests/EitherKey/LeakRules.lean
  check tests/EitherKey/WrongPairs.lean
else
  echo "NOT RUN: the kernel proofs of the EitherKey file. Pass --kernel to run them." >&2
fi
unset LEAN_PATH
cargo build --locked --manifest-path runtime/Cargo.toml --example public_fields >&2
program="$CARGO_TARGET_DIR/debug/examples/public_fields"
python3 -B scripts/proofs/check-either-key.py "$scratch" "$scratch/fields.json" "$program"
if [[ $kernel == 1 ]]; then
  python3 -B scripts/proofs/check-either-key-disjunction.py "$scratch" "$scratch/both.zkir" \
    "$scratch/fields.json" "$program"
fi
