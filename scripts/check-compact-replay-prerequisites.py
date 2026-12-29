#!/usr/bin/env python3
"""Check the order of supported Lean commands in Compact replay receipts."""

import argparse
import json
from pathlib import Path
import re
import shlex


SCRATCH = re.compile(
    r'scratch=\$\(mktemp -d "\$PWD/build/experiments/[A-Za-z0-9._-]+X{6,8}"\)'
)
# Only the ampersands outside quoted or escaped text are shell operators.
BACKGROUND_OPERATOR = re.compile(r"""'[^']*'|"(?:\\.|[^"\\])*"|\\.|(&)""")
FRONTEND_IMPORTS = {"Noctium.Frontend", "Noctium.Modules"}
COMPILER_IMPORTS = FRONTEND_IMPORTS | {"Noctium.Backend.ArtifactBytes", "Noctium.Compiler"}
MAIN_IMPORTS = COMPILER_IMPORTS | {"Noctium.Cli"}
# Track only the modules the supported fixture recipes need.
BUILD_IMPORTS = {
    "noctium": MAIN_IMPORTS,
    "Noctium": COMPILER_IMPORTS,
    "Noctium:shared": COMPILER_IMPORTS,
    "Noctium.Cli": {"Noctium.Cli"},
    "Noctium.Compiler": COMPILER_IMPORTS,
    "Noctium.Frontend": FRONTEND_IMPORTS,
    "Noctium.Backend.ArtifactBytes": {"Noctium.Backend.ArtifactBytes"},
}
FIXTURE_IMPORTS = {
    "tests/NativeCallClaims.lean": {"Noctium.Frontend"},
    "tests/ArtifactBytes.lean": {"Noctium.Backend.ArtifactBytes"},
    "tests/modules/ForeignCurveGenericIdentity.lean": FRONTEND_IMPORTS,
    "tests/modules/JubjubGenericIdentity.lean": FRONTEND_IMPORTS,
}


def fixture_imports(path: str) -> set[str]:
    if path not in FIXTURE_IMPORTS:
        raise ValueError(f"unsupported command layout: unsupported Lean fixture {path!r}")
    return FIXTURE_IMPORTS[path]


def classify(command: str) -> tuple[str, set[str]]:
    if "\0" in command:
        raise ValueError("unsupported command layout: embedded NUL")
    if "\n" in command or "\r" in command:
        raise ValueError("unsupported command layout: expected a single command line")
    if command in (
        "set -euo pipefail",
        'mkdir -p "$PWD/build/experiments"',
        'trap \'rm -rf -- "$scratch"\' EXIT',
    ) or SCRATCH.fullmatch(command):
        return "setup", set()
    if any(match[1] for match in BACKGROUND_OPERATOR.finditer(command)):
        raise ValueError("unsupported command layout: background operator")
    try:
        words = shlex.split(command)
    except ValueError as error:
        raise ValueError(f"unsupported command layout: {error}") from error
    if not words or any(
        marker in word for word in words for marker in (";", "&&", "||", "|", "`", ">", "<")
    ):
        raise ValueError("unsupported command layout")
    if words[:2] == ["lake", "build"]:
        targets = words[2:]
        if not targets:
            return "prebuild", MAIN_IMPORTS
        imports = set()
        for target in targets:
            if target not in BUILD_IMPORTS:
                raise ValueError(f"unsupported command layout: unsupported Lake build target {target!r}")
            imports.update(BUILD_IMPORTS[target])
        return "prebuild", imports
    if words[:6] == ["lake", "env", "lean", "--run", "NoctiumMain.lean", "compile"] \
            and len(words) > 6:
        return "direct", MAIN_IMPORTS | fixture_imports(words[6])
    if words[:3] == ["lake", "env", "lean"] and len(words) == 4:
        return "direct", fixture_imports(words[3])
    if words[:4] == ["lake", "exe", "noctium", "compile"] and len(words) > 4:
        return "self-building", fixture_imports(words[4])
    if len(words) > 1 and words[0] == "node" \
            and words[1].startswith("tests/compact/") and words[1].endswith(".mjs"):
        return "other", set()
    if len(words) > 3 and words[0].startswith("NOCTIUM_") \
            and words[1] == "cargo" and words[2].startswith("+1.") and words[3] == "test":
        return "other", set()
    if words == ["python3", "scripts/check-compact-capability-register.py"]:
        return "other", set()
    raise ValueError("unsupported command layout")


def check(path: Path) -> tuple[int, str]:
    try:
        receipt = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, ValueError) as error:
        raise ValueError(f"{path}: invalid receipt JSON: {error}") from error
    if not isinstance(receipt, dict) or not isinstance(receipt.get("replay"), list):
        raise ValueError(f"{path}:/replay: expected a command array")
    commands = receipt["replay"]
    built_imports: set[str] = set()
    first_lean = None
    for index, command in enumerate(commands):
        if not isinstance(command, str):
            raise ValueError(f"{path}:/replay/{index}: expected a command string")
        try:
            kind, imports = classify(command)
        except ValueError as error:
            raise ValueError(f"{path}:/replay/{index}: {error}") from error
        if kind == "prebuild":
            built_imports.update(imports)
        elif kind in ("direct", "self-building"):
            if kind == "self-building":
                built_imports.update(MAIN_IMPORTS)
            missing = imports - built_imports
            if missing:
                raise ValueError(
                    f"{path}:/replay/{index}: Lean fixture command needs an earlier lake build "
                    f"covering {', '.join(sorted(missing))}"
                )
            if first_lean is None:
                first_lean = ("self-building compile" if kind == "self-building"
                              else "direct fixture after prebuild")
    if first_lean is None:
        raise ValueError(f"{path}:/replay: no supported Lean fixture command")
    return len(commands), first_lean


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipts", nargs="+", type=Path, help="JSON receipts with /replay command arrays")
    args = parser.parse_args()
    try:
        results = [(path, *check(path)) for path in args.receipts]
    except ValueError as error:
        parser.exit(1, f"{error}\n")
    for path, count, first in results:
        print(f"{path}: /replay: ok ({count} commands; {first})")


if __name__ == "__main__":
    main()
