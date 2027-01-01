#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# shellcheck source=scripts/noctium-dev-env.sh
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/shell-tests.XXXXXXXX")
trap 'rm -rf "${work:?}"' EXIT
python3 -B scripts/compact_tools.py --install >"$work/tools"
{
  read -r compiler
  read -r runtime
} <"$work/tools"
bash tests/compact/language-version.sh "$compiler" "$runtime"
bash tests/modules/import-view-name-resolution.sh "$work/import-view"
bash tests/modules/native-alias-wrapper-export.sh "$work/native-alias"
bash tests/modules/selected-circuit-visibility.sh "$work/selected-circuit"
bash tests/modules/check.sh
bash tests/pair-private-caller.sh "$work/pair-private-caller"
lake build +proofs.EffectCallLine
bash tests/proof-workbench.sh .lake/build/bin/noctium
bash tests/project-new.sh
bash tests/project-test.sh --without-replay-tests
bash tests/scalars/replay-bounded-scalars.sh
: "${CHROME:=$(command -v google-chrome)}"
export CHROME
bash tests/typescript-map-readback.sh
bash sdk/web/tests/package-cache.sh
bash scripts/check-model-traces.sh
echo 'PASS shell tests without another caller'
