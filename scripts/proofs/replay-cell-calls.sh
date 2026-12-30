#!/usr/bin/env bash
set -euo pipefail
if [[ ${1:-} != --kernel || $# != 1 ]]; then
  echo "usage: $0 --kernel" >&2
  exit 2
fi
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
lake build noctium
bytes=scripts/proofs/write-circuit-bytes.py
python3 -B "$bytes" tests/CellGate/Contract.lean enter --check
python3 -B "$bytes" tests/CellSwitch/Contract.lean switchOn --check
python3 -B "$bytes" tests/CellSwitch/Contract.lean look --check
python3 -B "$bytes" tests/CellLimits/Contract.lean addOne --check
python3 -B "$bytes" tests/CellLimits/MapContract.lean flip --check
python3 -B "$bytes" tests/CellRefusals/ConstantBytes.lean go --check
exec python3 -B scripts/check-unrun-lean.py --jobs 1 \
  proofs/TwoPersonBlindCircuit.lean proofs/TwoPersonBlind.lean \
  tests/TwoPersonCalls.lean tests/TwoPersonAttempts.lean \
  tests/CellGate/Circuit.lean tests/CellGate/Proof.lean \
  tests/CellSwitch/SwitchOn.lean tests/CellSwitch/Proof.lean
