#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$repo_root"
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch="$(mktemp -d "$repo_root/build/experiments/bounded-scalars-replay.XXXXXX")"
trap 'rm -rf "$scratch"' EXIT

# Keep local fixture modules ahead of any older copies in Lake's build tree.
unset LEAN_PATH
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Verification \
  Noctium.Verification.ScalarNormalization Noctium.Verification.SourceEffects \
  Noctium.Verification.BoundedScalarsImpact Noctium.Verification.BoundedScalarsRelation \
  Noctium.Verification.ArtifactCertificate Noctium.Verification.ImpactDecimal
imports="$scratch/imports"
mkdir -p "$imports/examples" "$imports/proofs"
lake_path="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$imports:$lake_path"
lean -D Elab.async=false -o "$imports/examples/BoundedScalars.olean" examples/BoundedScalars.lean
lean -D Elab.async=false -o "$imports/proofs/BoundedScalarsVerification.olean" \
  proofs/BoundedScalarsVerification.lean
lean -D Elab.async=false -D warningAsError=true -o "$imports/proofs/BoundedScalarsSourceHistory.olean" proofs/BoundedScalarsSourceHistory.lean
lean -D Elab.async=false -D warningAsError=true proofs/BoundedScalarsElaboration.lean
lean tests/scalars/BoundedScalarsPolicy.lean

# The independent sequence observer imports BoundedScalars without the examples prefix.
lean --root=examples -o "$imports/BoundedScalars.olean" examples/BoundedScalars.lean
lean --run tests/scalars/BoundedScalarsReplay.lean

generated="$scratch/generated"
if [[ $# -ne 0 ]]; then
  [[ $# -eq 2 && "$1" == --report-inputs && -d "$2" ]] || exit 2
  generated="$2/artifacts"
  mkdir "$generated"
fi
target=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
lean --run NoctiumMain.lean compile examples/BoundedScalars.lean \
  --target "$target" --emit ledger --output "$generated"

lean -D Elab.async=false -o "$imports/proofs/BoundedScalarsIdentity.olean" \
  proofs/BoundedScalarsIdentity.lean
lean -D Elab.async=false -o "$imports/proofs/BoundedScalarsOperation.olean" \
  proofs/BoundedScalarsOperation.lean
lean -D Elab.async=false -D warningAsError=true -o "$imports/proofs/BoundedScalarsPolicyBridge.olean" \
  proofs/BoundedScalarsPolicyBridge.lean
lean -D Elab.async=false -D warningAsError=true scripts/proofs/BoundedScalarsPolicyBridge.lean
lean -D Elab.async=false -D warningAsError=true -o "$imports/proofs/BoundedScalarsReconstruction.olean" \
  proofs/BoundedScalarsReconstruction.lean
lean -D Elab.async=false -D warningAsError=true -o "$imports/proofs/BoundedScalarsABI.olean" \
  proofs/BoundedScalarsABI.lean
lean -D Elab.async=false -D warningAsError=true -o "$imports/proofs/BoundedScalarsRawABI.olean" \
  proofs/BoundedScalarsRawABI.lean
lean -D Elab.async=false -D warningAsError=true -o "$imports/proofs/BoundedScalarsObservedSoundness.olean" \
  proofs/BoundedScalarsObservedSoundness.lean
lean -D Elab.async=false -D warningAsError=true -o "$imports/proofs/BoundedScalarsObservedHistory.olean" \
  proofs/BoundedScalarsObservedHistory.lean
lean -D Elab.async=false -D warningAsError=true --run \
  scripts/proofs/BoundedScalarsHistoryReplay.lean "$generated" "$scratch/history.json"
lean -D Elab.async=false -D warningAsError=true --run \
  scripts/proofs/BoundedScalarsReconstruction.lean "$generated"
lean -D Elab.async=false -D warningAsError=true --run \
  scripts/proofs/BoundedScalarsABI.lean "$generated" "$scratch/abi.json"
lean -D Elab.async=false -D warningAsError=true --run \
  scripts/proofs/BoundedScalarsRawABI.lean "$scratch/raw-abi.json"
lean --run tests/scalars/BoundedScalarsIdentity.lean "$generated"

# The report driver checks these exports against independent, reviewed pins.
if [[ $# -eq 2 ]]; then
  PATH="$(lake env printenv PATH)"
  export PATH
  leanexport proofs.BoundedScalarsVerification -- \
    Noctium.Verification.FunctionalObligation Noctium.Verification.PrivacyObligation \
    Noctium.BoundedScalarsVerification.policy propext Classical.choice Quot.sound \
    > "$2/source-model.ndjson"
  leanexport proofs.BoundedScalarsOperation -- \
    Noctium.BoundedScalarsOperation.soundness Noctium.BoundedScalarsOperation.completeness \
    propext Classical.choice Quot.sound > "$2/operation-model.ndjson"
fi

python3 - "$generated" "$target" <<'PY'
import json
from pathlib import Path
import runpy
import sys

checker = runpy.run_path("scripts/proofs/check-source-operation-artifacts.py")
expected = json.loads(Path("tests/bounded-scalars-audit-evidence.json").read_text())["operationArtifacts"]
actual = checker["bind_operation"](Path(sys.argv[1]), Path(sys.argv[2]),
                                   expected["targetProfile"]["sha256"], "BoundedScalars", "apply")
print(json.dumps(actual, sort_keys=True))
if actual != expected:
    raise SystemExit("BoundedScalars.apply differs from the retained operation record")
PY

NOCTIUM_BOUNDED_SCALARS_REPLAY_DIR="$generated" NOCTIUM_BOUNDED_SCALARS_ABI="$scratch/abi.json" \
  NOCTIUM_BOUNDED_SCALARS_RAW_ABI="$scratch/raw-abi.json" \
  NOCTIUM_BOUNDED_SCALARS_HISTORY="$scratch/history.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
    --test bounded_scalars_replay --test bounded_scalars_abi \
    -- --include-ignored --show-output --color never --format pretty | tee "$scratch/native.log"

for name in \
  bounded_scalars_private_config_rejects_duplicate_fields \
  bounded_scalars_raw_abi_matches_lean_projection \
  bounded_scalars_abi_matches_lean_projection \
  bounded_scalars_history_matches_the_lean_model \
  bounded_scalar_255_plus_255_is_checked_and_wrong_public_sum_is_rejected \
  zero_sum_replay_then_positive_write_and_state_rejection_match_native_321
do
  grep -Fxq "test $name ... ok" "$scratch/native.log" || {
    echo "Missing passing native test: $name" >&2
    exit 1
  }
done

grep -Fxq 'BoundedScalars native processor matched 6 Lean history steps.' "$scratch/native.log"
