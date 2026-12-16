#!/usr/bin/env bash
# Both callers prepare private scratch, fresh source oleans and the CLI output.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=${1:?expected replay directory}
[[ -s "$work/proofs/EligibilityRegistryVerification.olean" && -d "$work/artifacts" ]]
unset LEAN_PATH LEAN_SRC_PATH
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$base"
for module in EligibilityRegistry{Identity,Relation,Impact,Operation}; do
  lean -D Elab.async=false -D warningAsError=true \
    -o "$work/proofs/$module.olean" "proofs/$module.lean"
done
lean -D Elab.async=false -D warningAsError=true --run \
  scripts/proofs/EligibilityRegistryCheck.lean "$work/artifacts"
