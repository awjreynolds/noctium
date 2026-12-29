import argparse
import difflib
import json
import os
from pathlib import Path
import re
import runpy
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[2]
SOURCE = "proofs/PublishedStatements.lean"
RECORD = ROOT / "docs/review/published-statements.json"
TRUST = ROOT / "docs/trust.md"
READER = runpy.run_path(str(ROOT / "scripts/check-reader-pages.py"))


def published(root=ROOT):
    names = set()
    for page in (READER["THEOREMS"], READER["COMPILER"]):
        text = (root / page).read_text()
        linked = set()
        for name, target in READER["NAMED"].findall(text):
            path = root / READER["linked"](page, target)
            if not path.is_file():
                raise ValueError(f"{page}: missing source for {name}: {target}")
            source = path.read_text()
            found = re.search(READER["KIND"].format(re.escape(name)), source, re.MULTILINE)
            if not found:
                raise ValueError(f"{page}: {target} does not declare {name}")
            if found[1] == "theorem":
                names.add(READER["qualified"](source, name))
                linked.add(name)
        for name in re.findall(r"^theorem\s+([\w.]+)", text, re.MULTILINE):
            if name not in linked:
                raise ValueError(f"{page}: missing theorem link for {name}")
    if not names:
        raise ValueError("no published theorems")
    return sorted(names)


ITEMS = (
    "Lean's kernel", "Lean's compiler", "Elaboration", "[Three fast functions]", "Your own rule",
    "Ledger instructions", "ZKIR rows", "Midnight's proof system", "Hash and curve functions",
    "The ledger and its nodes", "The [Rust host]", "The build tools and packages",
)


def trust_page(text, rows):
    found = []
    result = []
    for line in text.splitlines():
        if line.startswith("| "):
            cells = line.split("|")[1:-1]
            if len(cells) not in (3, 4):
                raise ValueError(f"unexpected trust row {line}")
            subject = cells[0].strip()
            if subject in ("You trust", "Model"):
                value = "Theorems with a formal premise"
            elif subject == "---":
                value = "---"
            else:
                item = next((key for key in ITEMS if subject.startswith(key)), None)
                if not item:
                    raise ValueError(f"unclassified trust item {subject}")
                found.append(item)
                uses = []
                for row in rows:
                    if item == "Lean's kernel" and row["axioms"]:
                        uses.append(row["name"])
                    if item == "Hash and curve functions" and any(
                        p.split(".")[-1] in ("Coordinates", "HashAgreement") for p in row["premises"]
                    ):
                        uses.append(row["name"])
                value = ", ".join(f"`{name}`" for name in uses) or "None"
            line = "|" + "|".join(cells[:3]) + f"| {value} |"
        result.append(line)
    if tuple(found) != ITEMS:
        raise ValueError(f"missing or reordered trust item: {found}")
    return "\n".join(result) + "\n"


def differences(path, actual, wanted):
    if actual == wanted:
        return
    yield f"{path}: published evidence changed\n"
    if path == RECORD:
        try:
            old = {r["name"]: r for r in json.loads(actual)["theorems"]}
        except (ValueError, KeyError, TypeError):
            old = {}
        for row in json.loads(wanted)["theorems"]:
            name = row["name"]
            if old.pop(name, None) != row:
                yield f"changed theorem {name}\n"
        for name in old:
            yield f"removed theorem {name}\n"
    yield from difflib.unified_diff(actual.splitlines(True), wanted.splitlines(True),
                                    str(path), "Lean output", n=1)


def compare(path, wanted):
    actual = path.read_bytes().decode() if path.exists() else ""
    changes = list(differences(path, actual, wanted))
    sys.stderr.writelines(changes)
    return not changes


def verify(generated, write=False):
    rows = json.loads(generated)["theorems"]
    trust = trust_page(TRUST.read_text(), rows)
    if write:
        RECORD.write_text(generated)
        TRUST.write_text(trust)
    elif not all([compare(RECORD, generated), compare(TRUST, trust)]):
        return 1
    print(f"Published statements: {len(rows)} theorems and trust rows checked")
    return 0


def check(write):
    started = time.monotonic()
    runner = runpy.run_path("scripts/check-unrun-lean.py")
    parent = ROOT / "build/experiments"
    parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=parent) as work:
        output = Path(work) / "statements.json"
        os.environ["NOCTIUM_PUBLISHED_STATEMENTS"] = str(output)
        if runner["check_selected"]([SOURCE]):
            return 1
        status = verify(output.read_text(), write)
    print(f"Published statements including imports: {time.monotonic() - started:.1f}s")
    return status


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--names", action="store_true")
    mode.add_argument("--compare", type=Path)
    args = parser.parse_args()
    os.chdir(ROOT)
    if args.names:
        print("\n".join(published()))
    elif args.compare:
        sys.exit(verify(args.compare.read_text()))
    else:
        sys.exit(check(args.write))
