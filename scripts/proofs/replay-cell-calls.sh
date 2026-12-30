#!/usr/bin/env bash
set -euo pipefail
recorded=()
if [[ ${2:-} == --record ]]; then recorded+=(--record); fi
if [[ ${1:-} != --kernel || $# != $((1 + ${#recorded[@]})) ]]; then
  echo "usage: $0 --kernel [--record]" >&2
  exit 2
fi
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/cell-calls.XXXXXXXX")
trap 'rm -rf -- "${scratch:?}"' EXIT
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json

lake build noctium Noctium.Verification.EntryTactic Noctium.Verification.EntryAcceptTactic >&2
bytes=scripts/proofs/write-circuit-bytes.py
python3 -B "$bytes" examples/CellProof/Contract.lean inspect --check
python3 -B "$bytes" examples/TwoPersonBlind/Contract.lean approve --check proofs/CircuitBytes.lean
python3 -B "$bytes" tests/CellGate/Contract.lean enter --check
python3 -B "$bytes" tests/CellSwitch/Contract.lean switchOn --check
python3 -B "$bytes" tests/CellSwitch/Contract.lean look --check
python3 -B "$bytes" tests/CellLimits/Contract.lean addOne --check
python3 -B "$bytes" tests/CellLimits/MapContract.lean flip --check
python3 -B "$bytes" tests/CellRefusals/ConstantBytes.lean go --check

.lake/build/bin/noctium compile examples/openzeppelin/ConfidentialToken.lean --target "$profile" \
  --emit ledger --emit witness --output "$scratch/token" >&2
export NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR="$scratch/token"
export NOCTIUM_PROOF_JOBS=4 LEAN_NUM_THREADS=1
# shellcheck source=scripts/proofs/mint-source-closure.sh
source scripts/proofs/mint-source-closure.sh --proof-only proofs.CellCall proofs.CircuitBytes \
  proofs.TwoPersonCells proofs.TwoPersonBlindSource proofs.TwoPersonBlindHistory \
  proofs.TwoPersonAttempts proofs.EitherKeySource >&2
for source in proofs/TwoPersonBlindCircuit.lean proofs/TwoPersonBlind.lean \
  tests/TwoPersonCalls.lean tests/TwoPersonAttempts.lean \
  tests/EitherKey/NoCaller.lean tests/EitherKey/EarlierRules.lean \
  tests/TwoPerson/NoSender.lean tests/TwoPerson/MoreReads.lean \
  tests/TwoPerson/EarlierRules.lean tests/TwoPerson/WrongPairs.lean \
  tests/CellGate/Contract.lean tests/CellGate/EnterBytesFront.lean \
  tests/CellGate/EnterBytesBack.lean tests/CellGate/EnterBytes.lean \
  tests/CellGate/State.lean tests/CellGate/Circuit.lean tests/CellGate/Proof.lean \
  tests/CellSwitch/Contract.lean tests/CellSwitch/SwitchOnBytesFront.lean \
  tests/CellSwitch/SwitchOnBytesBack.lean tests/CellSwitch/SwitchOnBytes.lean \
  tests/CellSwitch/State.lean tests/CellSwitch/SwitchOn.lean tests/CellSwitch/Proof.lean \
  tests/CellSwitch/LookBytes.lean tests/CellSwitch/Look.lean; do
  mkdir -p "$scratch/oleans/$(dirname "$source")"
  isolated_lean -D warningAsError=true -o "$scratch/oleans/${source%.lean}.olean" "$source"
  echo "PASS $source"
done
LEAN_PATH="$scratch/oleans:$base_lean_path" \
  python3 -B scripts/proofs/check-two-code-second-kernel.py "${recorded[@]+"${recorded[@]}"}"
