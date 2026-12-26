#!/usr/bin/env python3
"""Compare the saved ConfidentialToken test circuits with fresh compiler output.

The Rust tests embed these files, so stale copies would test an old circuit.
Build noctium first (lake build noctium). Run with --write after a reviewed
compiler or source change to replace the saved files.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "examples/openzeppelin/ConfidentialToken.lean"
PROFILE = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
FIXTURES = ROOT / "runtime/tests/fixtures/confidential-token/321"
REGENERATE = "python3 scripts/check-confidential-token-fixtures.py --write"


def emit(output: Path, profile: str = PROFILE) -> None:
    command = ["lake", "env", ".lake/build/bin/noctium", "compile", SOURCE, "--target", profile]
    command += ["--emit", "ledger", "--emit", "witness", "--output", str(output)]
    result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, check=False)
    if result.returncode != 0:
        raise RuntimeError(f"compiling {SOURCE} failed:\n{result.stdout}{result.stderr}")


def saved_names(emitted: Path) -> set[str]:
    """Names the fixture directory must hold. The control file embeds each witness.json binding."""
    return {
        path.name
        for path in emitted.iterdir()
        if path.name != "noctium.json" and not path.name.endswith(".witness.json")
    }


def differences(fixtures: Path, emitted: Path) -> list[str]:
    expected_target = json.loads((ROOT / PROFILE).read_bytes())["name"]
    target = json.loads((emitted / "noctium.json").read_bytes())["target"]
    if target != expected_target:
        return [f"wrong profile: compiled for {target}, expected {expected_target}"]
    fresh, saved = saved_names(emitted), {path.name for path in fixtures.iterdir()}
    if not any(name.endswith(".zkir") for name in fresh):
        return ["the compiler emitted no relations"]
    return [
        *(f"missing: {name}" for name in sorted(fresh - saved)),
        *(f"no longer emitted: {name}" for name in sorted(saved - fresh)),
        *(
            f"changed: {name}"
            for name in sorted(fresh & saved)
            if (fixtures / name).read_bytes() != (emitted / name).read_bytes()
        ),
    ]


def write(fixtures: Path, emitted: Path) -> None:
    fresh = saved_names(emitted)
    for path in fixtures.iterdir():
        if path.name not in fresh:
            path.unlink()
    for name in fresh:
        (fixtures / name).write_bytes((emitted / name).read_bytes())


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the saved files")
    args = parser.parse_args()
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=scratch, prefix="token-fixtures.") as directory:
        emitted = Path(directory)
        emit(emitted)
        if args.write:
            write(FIXTURES, emitted)
        found = differences(FIXTURES, emitted)
    if found:
        print("\n".join(found), file=sys.stderr)
        print(f"Saved token circuits are stale. Review, then run: {REGENERATE}", file=sys.stderr)
        return 1
    print(f"{len(list(FIXTURES.iterdir()))} saved token files match fresh compiler output")
    return 0


if __name__ == "__main__":
    sys.exit(main())
