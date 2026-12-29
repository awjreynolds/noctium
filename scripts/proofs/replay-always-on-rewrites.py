#!/usr/bin/env python3
"""Compare relations before and after the rewrites that every lowering runs.

These are common subexpressions, Jubjub coordinate reuse, literal zero packing and
byte leaves. The compiler has no switch for them. This replay copies the lowerer
into a temporary module, removes its theorems and adds one switch for each. With
every switch on, the copy must emit the shipped bytes. The baselines are for
measurement only. Each switch is also turned off alone. The default range and
assertion passes run in every build. Relations are sized with the pinned mock
compiler. Accepted and rejected calls then run on both relations in the native
checker. --keys also derives verifier keys. Row counts and K do not measure
proving time. Run after sourcing noctium-dev-env.sh.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import runpy
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
PAIRS = runpy.run_path(str(ROOT / "scripts/proofs/replay-rewrite-identities.py"))
TOKEN, COST, run = PAIRS["TOKEN"], PAIRS["COST"], PAIRS["run"]
require, sha256, measure = PAIRS["require"], PAIRS["sha256"], PAIRS["measure"]
LOWERER = "Noctium.Backend.Zkir"
SOURCES = (PAIRS["PAYMENT"][0], PAIRS["PACKING"][0], TOKEN["SOURCE"])
# Each of these operations has an accepted and a rejected native call below.
OPERATIONS = (
    PAIRS["PAYMENT"][1],
    PAIRS["PACKING"][1],
    f"{TOKEN['PREFIX']}burn",
    f"{TOKEN['PREFIX']}transfer",
)
MODES = ("rows", "points", "zeros", "leaves", "before")
SRS = {**TOKEN["SRS"], **PAIRS["SRS"]}
CONTINUED = re.compile(r"\s|termination_by|decreasing_by|where|deriving|\||\)|\]|--")
THEOREM = re.compile(r"(@\[[^\]]*\] )?((private|protected) )?theorem ")
IMPORT = re.compile(r"^import (\S+)\n", re.MULTILINE)
REPEATED_IN_EACH_PART = re.compile(
    r"^(?:namespace (?:Noctium\.Backend\.Zkir|Internal)|end (?:Noctium\.Backend\.Zkir|Internal)"
    r"|open Lean|open Internal)\n",
    re.MULTILINE,
)

# Each edit names the number of places it must match in the lowerer.
SWITCHES = """structure Reuse where
  rows : Bool := true
  points : Bool := true
  zeros : Bool := true
  leaves : Bool := true

"""
FIND = """
def LowerState.findRow (state : LowerState) (key : ExpressionKey) : Option String :=
  if state.reuse.rows then state.expressions.find key else none

def LowerState.findPoint (state : LowerState) (point : String) : Option (String × String) :=
  if state.reuse.points then state.pointCoordinates.find point else none
"""
PACK_EVERY = """def packEvery : List String → LowerM String
  | [] => pure "0x00"
  | byte :: rest => do binary .add byte (← binary .mul "0x0001" (← packEvery rest))

def packBytes (bytes : List String) : LowerM String := do
  if !(← get).reuse.zeros then return ← packEvery bytes
"""
POINTS = "  pointCoordinates : List (String × (String × String)) := []\n"
REWRITES = "(rewrites : Rewrites := .disabled)"
GATE = "validateProduced entry.span (optimizedExpected rewrites expected) program"
ENTRY = "lowerPrunedEntrypoint state (Passes.pruneEntrypoint entry) rewrites"
EDITS = (
    ("Noctium.Backend.Zkir\n", "Noctium.Backend.ReuseBaseline\n", 2),
    ("namespace Noctium.Backend.ReuseBaseline\n",
     "namespace Noctium.Backend.ReuseBaseline\n\nopen Noctium.Backend.Zkir (Rewrites optimizedInstructions optimizedExpected)\n", 1),
    (
        "structure LowerState where\n",
        f"{SWITCHES}structure LowerState where\n  reuse : Reuse := {{}}\n",
        1,
    ),
    (".expressions.lookup", ".findRow", 37),
    (".pointCoordinates.lookup", ".findPoint", 1),
    (POINTS, POINTS + FIND.replace(".find ", ".lookup "), 1),
    ("def packBytes (bytes : List String) : LowerM String :=\n", PACK_EVERY, 1),
    (
        "  if !value.packed then\n    if",
        "  if !value.packed && (← get).reuse.leaves then\n    if",
        2,
    ),
    (
        "!left.packed && !right.packed then",
        "!left.packed && !right.packed && (← get).reuse.leaves then",
        1,
    ),
    ("if leftLength % 31 == 0 then", "if leftLength % 31 == 0 && (← get).reuse.leaves then", 1),
    ("isWidenedByte value then", "isWidenedByte value && (← get).reuse.leaves then", 2),
    (
        "  lowerFixedByteAt 32 (31 - index) value\n",
        "  if !(← get).reuse.leaves then\n"
        "    return ← lowerFixedByteAt 32 index (← lowerFixedReverse 32 value)\n"
        "  lowerFixedByteAt 32 (31 - index) value\n",
        1,
    ),
    (f"(entry : Entrypoint)\n    {REWRITES}",
     f"(entry : Entrypoint)\n    {REWRITES} (gated : Bool := true)", 2),
    (REWRITES, f"{REWRITES} (reuse : Reuse := {{}})", 3),
    (".run {}", ".run {reuse}", 2),
    (f"← {GATE}", f"← if gated then {GATE} else pure program", 1),
    (f"← {ENTRY}\n", f"← {ENTRY} reuse gated\n", 1),
)


def without_theorems(source: str) -> str:
    """Drop every theorem with its comment. The definitions stay as they are."""
    kept, pending, block = [], [], []
    comment, keep = False, True
    for line in source.splitlines(keepends=True):
        if comment:
            pending.append(line)
            comment = "-/" not in line
        elif line.startswith("/-") or (line.startswith("@[") and line.rstrip().endswith("]")):
            pending.append(line)
            comment = line.startswith("/-") and "-/" not in line
        elif CONTINUED.match(line):
            (pending or block).append(line)
        else:
            kept += block if keep else []
            block, pending = [*pending, line], []
            keep = not THEOREM.match(line)
    return "".join([*kept, *(block if keep else [])])


def lowerer_parts() -> list[str]:
    """Return the modules of the lowerer, each after the parts that it imports."""
    ordered: list[str] = []

    def visit(module: str) -> None:
        for name in IMPORT.findall(module_path(module).read_text()):
            if name.startswith(f"{LOWERER}.") and name not in ordered:
                visit(name)
        ordered.append(module)

    visit(LOWERER)
    folder = module_path(LOWERER).with_suffix("")
    unused = {part.stem for part in folder.glob("*.lean")} - {
        name.removeprefix(f"{LOWERER}.") for name in ordered
    }
    require(not unused, f"the lowerer does not import {sorted(unused)}")
    return ordered


def module_path(module: str) -> Path:
    return ROOT / f"{module.replace('.', '/')}.lean"


def joined_lowerer() -> str:
    """Join the parts of the lowerer into the text of one module."""
    texts = [module_path(module).read_text() for module in lowerer_parts()]
    needed = dict.fromkeys(name for text in texts for name in IMPORT.findall(text))
    imports = "".join(f"import {name}\n" for name in needed if not name.startswith(LOWERER))
    bodies = [REPEATED_IN_EACH_PART.sub("", IMPORT.sub("", text)) for text in texts]
    body = "".join(bodies).replace("Internal.", "")
    opened = f"open Lean\nopen {LOWERER} (instruction)\n"
    return f"{imports}\nnamespace {LOWERER}\n\n{opened}\n{body}\nend {LOWERER}\n"


def baseline_source() -> str:
    source = without_theorems(joined_lowerer())
    for old, new, count in EDITS:
        found = source.count(old)
        require(found == count, f"the lowerer changed: expected {count} of {old!r}, found {found}")
        source = source.replace(old, new)
    return source


def emit(root: Path) -> dict[str, dict[str, str]]:
    """Emit shipped artifacts, then every baseline. Return the producer verdicts."""
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
    run("lake", "build", "Noctium.Cli", "Noctium.Compiler", "Noctium.Frontend", env=env)
    base = run("lake", "env", "printenv", "LEAN_PATH", env=env).stdout.strip()
    for source, output in zip(SOURCES, ("codec", "packing", "default"), strict=True):
        PAIRS["emit"](source, root / output)
    imports = root / "imports"
    env["LEAN_PATH"] = f"{imports}:{base}"
    (root / "ReuseBaseline.lean").write_text(baseline_source())
    lean = ("lean", "-D", "Elab.async=false")
    imports.mkdir()
    module = root / "ReuseBaseline.lean"
    run(*lean, "-D", "warningAsError=true", f"--root={root}", "-o",
        imports / "ReuseBaseline.olean", module, env=env)
    for source in SOURCES:
        target = (imports / source).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        run(*lean, "-o", target, source, env=env)
    log = run("lean", "--run", "scripts/proofs/AlwaysOnBaseline.lean", root, env=env).stdout
    (root / "unoptimized").mkdir()
    run("lean", "--run", "scripts/proofs/TokenUnoptimized.lean", root / "unoptimized", env=env)
    verdicts: dict[str, dict[str, str]] = {}
    for line in log.splitlines():
        mode, name, verdict = line.split("\t")
        verdicts.setdefault(name, {})[mode] = verdict
    return verdicts


def shipped(root: Path) -> dict[str, bytes]:
    paths = [p for d in ("codec", "packing", "default") for p in (root / d).glob("*.zkir")]
    return {path.stem: path.read_bytes() for path in paths}


def check_copy(root: Path, verdicts: dict[str, dict[str, str]]) -> int:
    """With every switch on, the copied lowerer is the shipped one for each operation."""
    default = shipped(root)
    for name in verdicts:
        same = (root / "same" / f"{name}.zkir").read_bytes()
        require(
            same == default[name] and verdicts[name]["same"] == "accepted",
            f"the copied lowerer does not emit the shipped bytes of {name}",
        )
    return len(verdicts)


def compare(root: Path, binary: Path, verdicts: dict[str, dict[str, str]]) -> dict:
    report = {}
    default = shipped(root)
    for name in OPERATIONS:
        sizes = {"default": measure(binary, default[name], root)}
        for mode in MODES:
            relation = (root / mode / f"{name}.zkir").read_bytes()
            if relation != default[name]:
                verdict = {"producer": verdicts[name][mode]}
                sizes[mode] = {**measure(binary, relation, root), **verdict}
        report[name] = sizes
    return report


def native_checks(root: Path) -> list[str]:
    """Run accepted and rejected calls on the shipped relations and the baselines."""
    log = TOKEN["native_checks"](root, root / "unoptimized")
    pairs = root / "pairs"
    for mode in ("before", "default"):
        (pairs / mode).mkdir(parents=True)
        for directory, operation in (
            ("codec", PAIRS["PAYMENT"][1]),
            ("packing", PAIRS["PACKING"][1]),
        ):
            plan = f"{operation}.impact.json"
            (pairs / mode / plan).write_bytes((root / directory / plan).read_bytes())
            source = root / (directory if mode == "default" else mode)
            relation = f"{operation}.zkir"
            (pairs / mode / relation).write_bytes((source / relation).read_bytes())
    case = "always_on_rewrites_keep_both_verdicts"
    return log + PAIRS["native_checks"](
        pairs, ("rewrite_identities", "always_on_rewrites"), (case,)
    )


def add_keys(root: Path, binary: Path, params: Path, report: dict) -> None:
    """Record the verifier identity of every relation the pinned parameters can hold."""
    default = shipped(root)
    for name, sizes in report.items():
        held = [mode for mode in sizes if sizes[mode]["k"] in SRS]
        require(len(held) > 1 and "default" in held, f"no pinned parameters for a pair of {name}")
        for mode in held:
            path = root / mode / f"{name}.zkir"
            relation = default[name] if mode == "default" else path.read_bytes()
            digest = TOKEN["verifier_digest"](binary, relation, params, root)
            sizes[mode]["verifierKeySha256"] = digest
        # Opening a known point again adds an instruction and no constraint, so a
        # changed relation of the same size may keep its verifier key.
        rows = {row["verifierKeySha256"]: row["rows"] for row in map(sizes.get, held)}
        require(
            all(rows[sizes[mode]["verifierKeySha256"]] == sizes[mode]["rows"] for mode in held),
            f"{name} changed size without a new verifier key",
        )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path, help="the published zkir-v4 program")
    parser.add_argument("--keys", type=Path, metavar="SRS_DIR", help="also derive verifier keys")
    args = parser.parse_args()
    binary, tool = COST["published_program"](args.program)
    for k, pin in SRS.items() if args.keys else ():
        digest = sha256((args.keys / f"bls_midnight_2p{k}").read_bytes())
        require(digest == pin, f"wrong K{k} parameters")
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=scratch, prefix="always-on-rewrites.") as directory:
        root = Path(directory)
        verdicts = emit(root)
        copied = check_copy(root, verdicts)
        report = compare(root, binary, verdicts)
        checks = native_checks(root)
        if args.keys:
            add_keys(root, binary, args.keys.resolve(), report)
    result = {
        "lowererSha256": {
            str(path.relative_to(ROOT)): sha256(path.read_bytes())
            for path in map(module_path, lowerer_parts())
        },
        "sourceSha256": {source: sha256((ROOT / source).read_bytes()) for source in SOURCES},
        "profileSha256": COST["PROFILE_PIN"],
        "tool": tool,
        "method": "zkir mock-compile",
        "shippedBytesReproduced": copied,
        "operations": report,
        "nativeChecks": checks,
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
