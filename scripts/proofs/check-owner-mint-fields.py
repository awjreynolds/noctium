#!/usr/bin/env python3
"""Check the synthetic callee's private case without logging its contents."""
import os
from pathlib import Path
import subprocess
import sys


def main(case: str) -> int:
    root = Path(os.environ["NOCTIUM_MINT_FIELD_DIR"])
    project = Path(__file__).resolve().parents[2]
    circuit = root.parent / "emitted-token/OpenZeppelinPort.ConfidentialToken.mint.zkir"
    env = dict(os.environ, LEAN_PATH=(root / "lean-path").read_text())
    env.pop("LEAN_SRC_PATH", None)
    result = subprocess.run(
        ["lean", "--run", "scripts/proofs/ConfidentialTokenMintLinkedAgreement.lean",
         env["NOCTIUM_MINT_FIELD_ORACLE"], str(circuit), case],
        cwd=project, env=env, capture_output=True, timeout=180, check=False)
    expected = [
        b"Lean/Rust mint case: 317 rows, 300 fields, 75 skips",
        b"linked mint: rebuilt both headers and 300 verified fields, parent and opening controls passed",
    ]
    if result.returncode or result.stdout.splitlines() != expected:
        return 1
    with (root / "passed").open("xb") as marker:
        marker.write(b"passed")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
