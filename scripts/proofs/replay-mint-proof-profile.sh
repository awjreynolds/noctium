#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
if ! [[ ( $# == 2 && $1 == --export-model ) ||
        ( $# == 3 && $1 == --trusted-model-sha256 ) ]]; then
  echo 'usage: replay-mint-proof-profile.sh --export-model NEW_FILE | --trusted-model-sha256 DIGEST NEW_DIR' >&2
  exit 2
fi
mode=$1
value=$2
if [[ $mode == --trusted-model-sha256 ]]; then
  [[ $value =~ ^[0-9a-f]{64}$ && ! -e $3 && ! -L $3 ]] || {
    echo "expected SHA-256 and a new report directory" >&2
    exit 2
  }
fi
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/mint-profile.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
{
  source scripts/proofs/mint-source-closure.sh --sync-elab \
    proofs.ConfidentialTokenMintProcessorStatement \
    proofs.ConfidentialTokenMintProcessorOperation proofs.ConfidentialTokenMintOperation
  lake build Noctium.Verification.GenericStateExportAudit > "$scratch/audit-build.log" || {
    cat "$scratch/audit-build.log"
    exit 1
  }
  export PATH="$(lake env printenv PATH)"
  export LEAN_PATH="$scratch/oleans:$base_lean_path"
  lean --root scripts/proofs -o "$scratch/oleans/MintModel.olean" scripts/proofs/MintModel.lean
  leanexport MintModel -- MintAudit.source MintAudit.credit MintAudit.processor MintAudit.packed \
    propext Classical.choice Quot.sound > "$scratch/model.ndjson"
} >&2
if [[ $mode == --export-model ]]; then
  python3 -B - "$scratch/model.ndjson" "$value" <<'PY'
import hashlib, shutil, sys
with open(sys.argv[1], "rb") as source, open(sys.argv[2], "xb") as destination:
    shutil.copyfileobj(source, destination)
    source.seek(0)
    print(hashlib.file_digest(source, "sha256").hexdigest())
PY
  exit 0
fi
leanexport MintModel -- \
  OpenZeppelinPort.ConfidentialTokenMintSupply.mint_operation_success \
  OpenZeppelinPort.ConfidentialTokenMintSupply.mint_recipient_credit \
  OpenZeppelinPort.ConfidentialTokenMintProcessorOperation.checked_processor_credits_recipient \
  OpenZeppelinPort.ConfidentialTokenMintProcessorStatement.packed_mint > "$scratch/proof.ndjson"
lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output "$scratch/artifacts" >&2
python3 -B scripts/proofs/check-mint-proof-profile.py "$scratch" "$value" "$3"
