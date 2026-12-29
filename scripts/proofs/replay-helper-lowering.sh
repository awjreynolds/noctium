#!/usr/bin/env bash
# Compile the helper test contract with the default options and replay the theorems
# that its emitted bytes follow the source helpers. No proving tool or network is used.
set -euo pipefail
if [[ $# != 0 ]]; then
  echo "usage: $0" >&2
  exit 2
fi
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/helper-lowering.XXXXXXXX")
trap 'rm -rf -- "${scratch:?}"' EXIT
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
profile_sha=3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871
echo "$profile_sha  $profile" | shasum -a 256 --check --quiet

unset LEAN_PATH LEAN_SRC_PATH
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend \
  Noctium.Verification.HelperRules Noctium.Verification.HelperShipped >&2
LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
export LEAN_PATH
mkdir -p "$scratch/imports"/{proofs,contracts,tests} "$scratch/artifacts"
for module in contracts/HelperLowering tests/HelperLowering proofs/HelperLowering; do
  lean -D Elab.async=false -D warningAsError=true \
    -o "$scratch/imports/$module.olean" "$module.lean" >&2
done

lean --run NoctiumMain.lean compile contracts/HelperLowering.lean --target "$profile" \
  --emit ledger --output "$scratch/vault" >&2
find "$scratch/vault" -name '*.zkir' -exec cp {} "$scratch/artifacts/" \;

HELPER_ARTIFACTS="$scratch/artifacts" lean -D Elab.async=false -D warningAsError=true \
  scripts/proofs/HelperLowering.lean
(cd "$scratch/artifacts" && shasum -a 256 HelperLowering.Vault.{transfer,batch}.zkir)
