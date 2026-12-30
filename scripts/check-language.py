import json
import os
import re
import runpy
import subprocess
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = ROOT / "docs/language"
ROW = re.compile(
    r"\| \[`([^`]+)`\]\(\.\./\.\./((?:contracts|examples|tests)/[\w/-]+\.lean)#L([1-9]\d*)\) "
    r"\| ([^|]+) \| (Rule|After|No|Context|Refused) \| <!-- (\w+) (\S+) -->"
)
CORRECTIONS = {
    "orphanDocumentation": "documentedCircuit",
    "unknownSizedType": "nltypeUInt_",
    "infixSubtraction": "nlexprSub(_,_)",
    "solidityEquality": "nlexprEq(_,_)",
    "unclosedConstructor": "nlstateConstructor(_)Where_End",
    "circuitCallWithMessage": "nlcstmtAssert_,_",
    "entryCallWithMessage": "nleffectAssert_,_",
    "constructorCallWithMessage": "nlconstructorinitAssert_,_",
}


rules = runpy.run_path(str(ROOT / "scripts/language_coverage.py"))
VARIANTS = {
    ("nleffect", "nleffectReceiveCoin(_,_)As_@restricted"): r", nativeToken\(\)\) as ",
    ("nleffect", "nleffect__As_@isFull"): r"^isFull ",
    ("command", "noctiumAuthoredWitnessCircuitCommand@using-with"): r" using \w+ with \w+ where ",
    ("command", "noctiumAuthoredWitnessCircuitCommand@expose"): r" expose checkedCircuit where ",
    ("command", "sourceFunctionCommand@with"): r" with \w+ where ",
    ("command", "witnessCircuitCommand@expose"): r' entry "[^"]+" expose checkedCircuit$',
}


class Row(NamedTuple):
    file: str
    start: str
    snippet: str
    meaning: str
    status: str


def coverage(category, kind):
    return "Refused" if kind in CORRECTIONS else rules["classify"](category, kind)


def check_row(key, row):
    if row.status != coverage(*key):
        raise ValueError(f"{key}: wrong check label {row.status}")
    if key in VARIANTS and not re.search(VARIANTS[key], row.snippet):
        raise ValueError(f"{key}: missing clause")
    if "ReceiveCoin" in key[1]:
        unrestricted = re.search(r", anyColor\) as \w+$", row.snippet)
        if bool(unrestricted) != ("@" not in key[1]) or not row.meaning.startswith(
                "Unrestricted." if unrestricted else "Restricted."):
            raise ValueError(f"{key}: wrong colour filter")
    if key[1] == "nlexprToBytes32(_)" and "Native wire reference" not in row.meaning:
        raise ValueError("Missing toBytes32 operand restriction")
    if key[1] == "nlupdateEmitEvent(_,_)" and "ledger writes no event" not in row.meaning:
        raise ValueError("Missing ledger event limit")
    if "KeepingNumber" in key[1] and not all(phrase in row.meaning for phrase in (
            "without advancing the counter", "Fresh keys share", "Duplicates keep their first assignment")):
        raise ValueError(f"{key}: missing numbering behaviour")


def check_variants(rows):
    variants = {key for key in rows if "@" in key[1]}
    if variants != VARIANTS.keys():
        raise ValueError(f"Missing or unknown variants: {variants ^ VARIANTS.keys()}")


def read_events():
    table = (REFERENCE / "assets.md").read_text().split("## Event fields\n")[1].split("## ")[0]
    events = {}
    for line in table.splitlines():
        if line.startswith("| ") and not line.startswith(("| Event |", "| ---")):
            name, fields, status = line[2:-2].split(" | ")
            if name in events:
                raise ValueError(f"Duplicate event {name}")
            events[name] = fields, status
    return events


def check_events(events, expected):
    frontend = rules["definition"]("Noctium/Frontend/Core/Events.lean", "eventKind")
    names = set(re.findall(r'\| "(\w+)" => pure', frontend))
    if names != expected.keys():
        raise ValueError(f"Missing or unknown event schemas: {names ^ expected.keys()}")
    if events != expected:
        raise ValueError(f"Expected event fields and labels: {expected}")


def read_rows():
    rows = {}
    for page in sorted(REFERENCE.glob("*.md")):
        in_events = False
        for number, line in enumerate(page.read_text().splitlines(), 1):
            if page.name == "assets.md" and line == "## Event fields":
                in_events = True
            if line.startswith("## ") and line != "## Event fields":
                in_events = False
            if in_events or not line.startswith("|") or line.startswith(("| Syntax and example |", "| --- |")):
                continue
            match = ROW.fullmatch(line)
            if not match:
                raise ValueError(f"{page}:{number}: malformed language row")
            snippet, file, start, meaning, status, category, kind = match.groups()
            if not meaning.strip() or (status == "Refused") != (kind in CORRECTIONS):
                raise ValueError(f"{page}:{number}: missing meaning or wrong refusal status")
            key = category, kind
            if key in rows:
                raise ValueError(f"{page}:{number}: duplicate {key}")
            rows[key] = Row(file, start, snippet, meaning, status)
    return rows


def excerpt(source):
    return re.sub(r'"(?:\\.|[^"\\])*"|\s+', lambda m: " " if m[0].isspace() else m[0], source).strip()


def check(rows, inventory):
    kinds = set()
    examples = set()
    events = {}
    for line in inventory.splitlines():
        tag, _, data = line.partition(" ")
        if tag == "kind":
            key = tuple(json.loads(data))
            if key in kinds:
                raise ValueError(f"Duplicate parser kind {key}")
            kinds.add(key)
        elif tag == "event":
            name, fields, width = json.loads(data)
            events[name] = fields or "None", rules["event_status"](int(width))
        elif tag == "example":
            file, start, kind, text = json.loads(data)
            examples.add((kind, file, start, excerpt(text)))
    base = {key for key in rows if key not in VARIANTS}
    if not kinds or kinds != base:
        raise ValueError(f"Missing rows: {sorted(kinds - base)}\n"
                         f"Unknown rows: {sorted(base - kinds)}")
    check_variants(rows)
    for key, row in rows.items():
        check_row(key, row)
    check_events(read_events(), events)
    missing = [(key, row) for key, row in rows.items()
               if (CORRECTIONS.get(key[1], key[1].split("@")[0]), *row[:3]) not in examples]
    if missing:
        raise ValueError(f"Examples missing from parsed declarations: {missing}")


def main():
    runpy.run_path(str(ROOT / "scripts/build_queue.py"))["enter"](ROOT)
    os.chdir(ROOT)
    rows = read_rows()
    sources = sorted({row.file for row in rows.values()} | {"examples/StandardEvents.lean"})
    subprocess.run(["lake", "build", "Noctium.Frontend"], cwd=ROOT, check=True)
    result = subprocess.run(
        ["lake", "env", "lean", "scripts/LanguageKinds.lean"], cwd=ROOT,
        env=dict(os.environ, NOCTIUM_LANGUAGE_SOURCES="\n".join(sources)),
        text=True, stdout=subprocess.PIPE,
    )
    if result.returncode:
        print(result.stdout)
        result.check_returncode()
    check(rows, result.stdout)
    print(f"Matched {len(rows) - len(VARIANTS)} parser kinds and {len(VARIANTS)} variants. "
          f"Building {len(sources)} example modules.", flush=True)
    runner = runpy.run_path(str(ROOT / "scripts/check-unrun-lean.py"))
    if runner["check_selected"]([*sources, "scripts/LanguageCoverage.lean"]):
        raise SystemExit("Language example compilation failed")
    print(f"Language reference passed: {len(rows)} rows, {len(sources)} modules.")


if __name__ == "__main__":
    main()
