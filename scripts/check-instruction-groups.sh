#!/usr/bin/env bash
set -euo pipefail

artifacts=${1:?usage: check-instruction-groups.sh ARTIFACT_DIRECTORY}
fixtures=runtime/tests/fixtures

lake build Noctium.Backend.Impact.EvaluatedJson Noctium.Verification.LedgerInstructionMeaning Noctium.Semantics Noctium.EntryPointHash

lake env lean --run tests/ImpactVmGroups.lean >"$artifacts/impact-vm-groups.json"
cmp "$fixtures/impact-vm-groups.json" "$artifacts/impact-vm-groups.json"

lake env lean --run tests/LedgerInstructionChanges.lean "$fixtures/impact-vm-groups.json" \
  "$fixtures/ledger-instruction-changes.json" >"$artifacts/ledger-instruction-changes.json"
cmp "$fixtures/ledger-instruction-changes.json" "$artifacts/ledger-instruction-changes.json"
