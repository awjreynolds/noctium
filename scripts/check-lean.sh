#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Build every library module before checking standalone test imports.
python3 - <<'PY'
from pathlib import Path
import subprocess

modules = sorted(".".join(path.with_suffix("").parts) for path in Path("Noctium").rglob("*.lean"))
subprocess.run(["lake", "build", "Noctium", "noctium", "noctium", *modules], check=True)
for source in sorted(Path("tests").glob("*.lean")):
    if source == Path("tests/UInt128LedgerReadBoundArtifacts.lean"):
        # This fixture needs the generated import and artifacts created below.
        continue
    print(f"Checking {source}", flush=True)
    subprocess.run(["lake", "env", "lean", str(source)], check=True)
PY

lake build Noctium.Verification.UInt128ReadBound
mkdir -p .lake/build/lib/lean/tests build/experiments
lake env lean -o .lake/build/lib/lean/tests/UInt128BoundProbe.olean tests/UInt128BoundProbe.lean
artifact_dir="$(mktemp -d build/experiments/uint128-ledger-read.XXXXXX)"
trap 'rm -rf "$artifact_dir"' EXIT
.lake/build/bin/noctium compile tests/UInt128BoundProbe.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output "$artifact_dir/strict"
.lake/build/bin/noctium compile tests/UInt128BoundProbe.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --ledger-read-bound UInt128BoundProbe.readSupply --output "$artifact_dir/optimized"
NOCTIUM_UINT128_READ_BOUND_ARTIFACT_DIR="$artifact_dir" \
  lake env lean tests/UInt128LedgerReadBoundArtifacts.lean

lake exe noctium check examples/PrivateClaim.lean
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch" "$artifact_dir"' EXIT
lake exe noctium compile examples/PrivateClaim.lean --output "$scratch/claim"
bash scripts/proofs/check-private-claim.sh
bash tests/component-disclosure-cli.sh
