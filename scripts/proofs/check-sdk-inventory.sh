#!/usr/bin/env bash
# Read the very same WitnessSource output the caller will consume.
set -euo pipefail
scratch=${1:?absolute scratch directory}
witness=${2:?absolute WitnessSource output directory}
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
.lake/build/bin/noctium compile contracts/ConstructorPreflight.lean --target "$profile" \
  --output "$scratch/ctor" --emit ledger --bindings typescript
mkdir -p "$scratch/imports/contracts"
(
  export LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
  for name in WitnessSource ConstructorPreflight; do
    lean -o "$scratch/imports/contracts/$name.olean" "contracts/$name.lean"
  done
  lean --run scripts/proofs/SDKOperationRegistry.lean > "$scratch/lean-registry.json"
)
python3 -B scripts/proofs/check-sdk-operation-registry.py "$scratch/lean-registry.json" \
  "$witness" "$scratch/ctor" --summary "$scratch/sdk-registry.txt" > "$scratch/sdk-registry.json"
