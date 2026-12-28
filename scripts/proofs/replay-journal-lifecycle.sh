#!/usr/bin/env bash
# Compare Lean journal projections to the production Rust state machine.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/journal-lifecycle.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
unset LEAN_PATH LEAN_SRC_PATH
lake build Noctium.Witness.HostCasCorrelation >&2
mkdir -p "$scratch/imports/proofs"
export LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
lean -DwarningAsError=true -o "$scratch/imports/proofs/JournalLifecycle.olean" \
  proofs/JournalLifecycle.lean >&2
lean -DwarningAsError=true --run scripts/proofs/JournalLifecycleReplay.lean > "$scratch/traces"
rustc +1.100.0 --edition=2024 scripts/proofs/replay-journal-lifecycle.rs -o "$scratch/replay"
python3 -B - "$scratch" <<'PY'
import hashlib
from pathlib import Path
import subprocess
import sys

scratch = Path(sys.argv[1])
traces = (scratch / "traces").read_bytes()
if hashlib.sha256(traces).hexdigest() != "4c9097b594f4fca878de9c58758438bf12bb4166eb33546201f56797d2c0a66d":
    raise SystemExit("Review the lifecycle prefixes, probes and observations before changing the pin")
command = [scratch / "replay"]
subprocess.run(command, input=traces, check=True)
for old, new in [
    (b"success success None Prepared", b"success success Invalid Prepared"),
    (b"submit accept RequestCas AwaitingCas", b"submit accept None AwaitingCas"),
    (b"accept commit+attempt Invalid AwaitingCas", b"accept commit+attempt DropJournal Committed"),
    (b"accept conflict DropJournal Conflicted", b"accept conflict DropJournal Committed"),
]:
    changed = traces.replace(old, new, 1)
    if changed == traces or subprocess.run(command, input=changed, capture_output=True).returncode != 1:
        raise SystemExit("Missing or ineffective lifecycle negative control")
print("Rejected changed retry, CAS issuance, crossed attempt and conflict projections.")
PY
