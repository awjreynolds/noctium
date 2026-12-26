#!/usr/bin/env python3
"""Export the two scalar lowering theorems and replay them in a fresh kernel.

`leanchecker --from-export` accepts any export whose proofs are correct, so this script first
checks that the export holds both theorems and no axiom beyond the three standard ones. It does not
check what the theorems say: tests/ScalarCircuitRoles.lean does. Needs Lean and Lake.
"""

from __future__ import annotations

from collections.abc import Iterable
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
MODULE = "Noctium.Verification.ScalarTranslation"
THEOREMS = {
    "Noctium.Verification.ScalarTranslationSoundness.lowerCircuit_sound",
    "Noctium.Verification.ScalarWitnessConstruction.lowerCircuit_complete",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def declarations(lines: Iterable[str]) -> dict[str, set[str]]:
    """Return the names of the theorems and axioms in an export."""
    names = {0: ""}
    found: dict[str, set[str]] = {"thm": set(), "axiom": set()}
    for line in lines:
        # Expressions make up nearly all of the export and hold no declaration.
        if not line.startswith(('{"in"', '{"thm"', '{"axiom"')):
            continue
        record = json.loads(line)
        if "in" in record:
            kind = "str" if "str" in record else "num"
            part = record[kind]
            text = str(part["str" if kind == "str" else "i"])
            names[record["in"]] = f"{names[part['pre']]}.{text}".lstrip(".")
        else:
            kind = "thm" if "thm" in record else "axiom"
            found[kind].add(names[record[kind]["name"]])
    return found


def check_contents(lines: Iterable[str]) -> None:
    """Refuse an export that lacks a theorem or holds another axiom."""
    found = declarations(lines)
    if missing := THEOREMS - found["thm"]:
        raise ValueError(f"the export lacks {', '.join(sorted(missing))}")
    if extra := found["axiom"] - AXIOMS:
        raise ValueError(f"the export holds other axioms: {', '.join(sorted(extra))}")


def main() -> int:
    if len(sys.argv) != 1:
        print(f"usage: {sys.argv[0]}", file=sys.stderr)
        return 2
    subprocess.run(["lake", "build", MODULE], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="noctium-scalar-roles-") as directory:
        export = Path(directory) / "roles.ndjson"
        with export.open("w") as output:
            roots = [*sorted(THEOREMS), *sorted(AXIOMS)]
            subprocess.run(["lake", "env", "leanexport", MODULE, "--", *roots],
                           cwd=ROOT, stdout=output, check=True)
        with export.open() as lines:
            check_contents(lines)
        subprocess.run(["lake", "env", "leanchecker", "--from-export", str(export)],
                       cwd=ROOT, check=True)
    print("a fresh kernel accepts both scalar lowering theorems")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
