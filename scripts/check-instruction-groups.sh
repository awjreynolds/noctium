#!/usr/bin/env bash
set -euo pipefail

artifacts=$(cd "${1:?usage: check-instruction-groups.sh ARTIFACT_DIRECTORY}" && pwd)
fixtures=runtime/tests/fixtures

lake env lean --run tests/ImpactVmGroups.lean >"$artifacts/impact-vm-groups.json"
cmp "$fixtures/impact-vm-groups.json" "$artifacts/impact-vm-groups.json"

lake env lean --run tests/LedgerInstructionChanges.lean "$fixtures/impact-vm-groups.json" \
  "$fixtures/ledger-instruction-changes.json" >"$artifacts/ledger-instruction-changes.json"
cmp "$fixtures/ledger-instruction-changes.json" "$artifacts/ledger-instruction-changes.json"

python3 tests/wide-root.py "$artifacts/wide-root"
