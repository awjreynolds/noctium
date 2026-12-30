#!/usr/bin/env python3
"""Check the theorems of the two-code release in nanoda, a kernel that is not Lean's own.

  LEAN_PATH=OLEANS check-two-code-second-kernel.py [--record]

It exports TwoPersonBlind.rules and the two theorems about rows of calls, with every declaration
that they need. Then four changed copies must be refused. The digest of the export must equal
docs/development/two-code-second-kernel.json. --record writes that file.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
RECORD = ROOT / "docs/development/two-code-second-kernel.json"
MODULE = "tests.TwoPersonAttempts"
HISTORIES = ("TwoPersonBlind.source_history", "TwoPersonBlind.circuit_history")
NAMES = ("TwoPersonRules.Rules", "TwoCodeRelease", "CircuitBytes.circuit")


def second_kernel():
    """Load the checker of the emergency stop with the names of this contract."""
    path = ROOT / "scripts/proofs/check-either-key-second-kernel.py"
    spec = importlib.util.spec_from_file_location("second_kernel", path)
    check = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(check)
    rules, contract, circuit = (("const", check.named(name)) for name in NAMES)
    check.THEOREM = "TwoPersonBlind.rules"
    check.STATEMENT = ("app", ("app", rules, contract), circuit)
    check.PRINTED = f"theorem {check.THEOREM} : {' '.join(NAMES)} := _\n"
    return check


def inspect_histories(export):
    """Refuse an export in which a theorem about a row of calls is missing or has no proof."""
    for name in HISTORIES:
        kind, body = export.declaration(name)
        if kind != "thm" or body["levelParams"] or not isinstance(body.get("value"), int):
            raise ValueError(f"{name} is no closed theorem with a proof")


def controls(check, export):
    """Name four changed exports and the refusal that each one must get."""
    named, theorem = check.named, check.THEOREM
    kind, body = export.declaration(theorem)
    place = export.places[named(theorem)]
    first = export.expressions
    other = next(key for key, name in export.names.items() if name == named("CircuitBytes.part0"))
    part = next(row["ie"] for row in map(json.loads, filter(
        re.compile(r'"const":').search, export.lines)) if row["const"]["name"] == other)
    outer = export.row(body["type"])["app"]
    yield "the statement names other bytes", check.MISMATCH, export.changed(
        place, {"app": {"fn": outer["fn"], "arg": part}, "ie": first},
        {kind: body | {"type": first}})
    yield "the theorem is an axiom", check.unpermitted(theorem), export.changed(place, {"axiom": {
        "name": body["name"], "levelParams": [], "type": body["type"], "isUnsafe": False}})
    top = max(export.names) + 1
    yield "one more axiom", check.unpermitted("added"), export.changed(
        place, {"in": top, "str": {"pre": 0, "str": "added"}},
        {"axiom": {"name": top, "levelParams": [], "type": body["type"], "isUnsafe": False}},
        {kind: body})
    _, good = export.declaration("CircuitBytes.part29")
    kind, bad = export.declaration("CircuitBytes.part30")
    yield "one part holds the bytes before it", check.MISMATCH, export.changed(
        export.places[named("CircuitBytes.part30")], {kind: bad | {"value": good["value"]}})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="write the record of this export")
    record = parser.parse_args().record
    check = second_kernel()
    tools = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    checker = tools / "bin/nanoda_bin"
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=scratch, prefix="two-code-kernel.") as name:
        directory = Path(name)
        path = directory / "rules.ndjson"
        with path.open("wb") as output:
            subprocess.run([tools / "bin/leanexport", MODULE, "--", *HISTORIES, check.THEOREM],
                           stdout=output, check=True, timeout=check.SECONDS)
        if path.stat().st_size > check.EXPORT:
            raise SystemExit(f"the export has {path.stat().st_size} bytes")
        export, found = check.accepted(checker, directory, path)
        inspect_histories(export)
        if max(export.places.values()) != export.places[check.named(check.THEOREM)]:
            raise SystemExit("the rules are not the last declaration, so the changed copies would be no exports")
        for title, reason, lines in controls(check, export):
            path.write_text("\n".join(lines) + "\n")
            code, output, seconds, _ = check.replay(checker, directory, path)
            if not check.refused(code, output, reason):
                raise SystemExit(f"{title}: no refusal: {code}\n{output[-2000:]}")
            print(f"refused in {seconds:.0f} s: {title}", flush=True)
    found |= {"theorems": [check.THEOREM, *HISTORIES]}
    del found["theorem"]
    if record:
        commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        RECORD.write_text(json.dumps({"commit": commit} | found, indent=2) + "\n")
    elif found != {key: value for key, value in json.loads(RECORD.read_text()).items() if key != "commit"}:
        raise SystemExit(f"accepted, but another export than the recorded one: {found}")


if __name__ == "__main__":
    sys.exit(main())
