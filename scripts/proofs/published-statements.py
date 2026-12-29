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
                module = ".".join(path.relative_to(root).with_suffix("").parts)
                names.add(f"{module} {name}")
                linked.add(name)
        for name in re.findall(r"^theorem\s+([\w.]+)", text, re.MULTILINE):
            if name not in linked:
                raise ValueError(f"{page}: missing theorem link for {name}")
    if not names:
        raise ValueError("no published theorems")
    return sorted(names)


def with_namespaces(row, root=ROOT):
    """Add every namespace that the module opens, also inside another one, for Lean to try."""
    module = row.split()[0]
    text = (root / (module.replace(".", "/") + ".lean")).read_text()
    spaces = list(dict.fromkeys(re.findall(r"^namespace ([\w.]+)$", text, re.MULTILINE)))
    nested = [f"{outer}.{inner}" for i, outer in enumerate(spaces) for inner in spaces[i + 1:]]
    return " ".join([row, *spaces, *nested])


ITEMS = (
    "Lean's kernel", "Lean's compiler", "Elaboration", "[Three fast functions]", "Your own rule",
    "Ledger instructions", "ZKIR rows", "Midnight's proof system",
    "Midnight's proofs and commitments", "Hash and curve functions",
    "The ledger and its nodes", "The [Rust host]", "The build tools and packages",
)


PREMISES = {
    "law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates": "Hash and curve functions",
    "Noctium.Verification.NativeRelation.HashAgreement": "Hash and curve functions",
    "scene : Noctium.EffectCall.Surrounds": None,
    "Noctium.Verification.ScalarNormalization.CanonicalInputs": None,
    "Noctium.Verification.GenericStateEncoding.AdmittedState": None,
    "law : True": None,
    **{f"{name} : Eq": None for name in ("checked", "modulus", "encoded", "lowered", "offered", "accepted")},
}

WITHOUT_TRUST_ITEM = {"Noctium.Compile.written_circuits": {"Eq", "Membership.mem"}}


def trust_page(text, rows):
    unknown = {p for row in rows for p in row["premises"]
               if p not in PREMISES and p not in WITHOUT_TRUST_ITEM.get(row["name"], ())}
    if unknown:
        raise ValueError(f"classify new premises before publication: {sorted(unknown)}")
    found = []
    result = []
    for line in text.splitlines():
        if "|" in line and not (line.startswith("| ") and line.endswith("|")):
            raise ValueError(f"unsupported trust row {line}")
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
                    if any(PREMISES.get(p) == item for p in row["premises"]):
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
        print("\n".join(map(with_namespaces, published())))
    elif args.compare:
        sys.exit(verify(args.compare.read_text()))
    else:
        sys.exit(check(args.write))
