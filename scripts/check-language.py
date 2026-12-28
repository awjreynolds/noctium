import json
import os
import re
import runpy
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = ROOT / "docs/language"
ROW = re.compile(
    r"\| \[`([^`]+)`\]\(\.\./\.\./((?:examples|tests)/[\w/-]+\.lean)#L([1-9]\d*)\) "
    r"\| ([^|]+) \| (Rule|After|No|Context|Refused) \| <!-- (\w+) (\S+) -->"
)
CORRECTIONS = {
    "unknownSizedType": "nltypeUInt_",
    "infixSubtraction": "nlexprSub(_,_)",
    "solidityEquality": "nlexprEq(_,_)",
    "unclosedConstructor": "nlstateConstructor(_)Where_End",
    "circuitCallWithMessage": "nlcstmtAssert_,_",
    "entryCallWithMessage": "nleffectAssert_,_",
    "constructorCallWithMessage": "nlconstructorinitAssert_,_",
}


def read_rows():
    rows = {}
    for page in sorted(REFERENCE.glob("*.md")):
        for number, line in enumerate(page.read_text().splitlines(), 1):
            if not line.startswith("|") or line.startswith(("| Syntax and example |", "| --- |")):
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
            rows[key] = file, start, snippet
    return rows


def excerpt(source):
    return " ".join(source.split())


def check(rows, inventory):
    kinds = set()
    examples = set()
    for line in inventory.splitlines():
        tag, _, data = line.partition(" ")
        if tag == "kind":
            kinds.add(tuple(json.loads(data)))
        elif tag == "example":
            file, start, kind, text = json.loads(data)
            examples.add((kind, file, start, excerpt(text)))
    if not kinds or kinds != rows.keys():
        raise ValueError(f"Missing rows: {sorted(kinds - rows.keys())}\n"
                         f"Unknown rows: {sorted(rows.keys() - kinds)}")
    missing = [(key, row) for key, row in rows.items()
               if (CORRECTIONS.get(key[1], key[1]), *row) not in examples]
    if missing:
        raise ValueError(f"Examples missing from parsed declarations: {missing}")


def main():
    os.chdir(ROOT)
    rows = read_rows()
    sources = sorted({file for file, _, _ in rows.values()})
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
    print(f"Matched {len(rows)} parser kinds. Building {len(sources)} example modules.", flush=True)
    runner = runpy.run_path(str(ROOT / "scripts/check-unrun-lean.py"))
    files = {name for name in runner["repository_files"](ROOT) if name.endswith(".lean")}
    jobs = runner["jobs_for"](sources, runner["imports"](ROOT, files))
    os.environ["LEAN_NUM_THREADS"] = "1"
    if runner["check"](jobs, {}, 4):
        raise SystemExit("Language example compilation failed")
    print(f"Language reference passed: {len(rows)} rows, {len(sources)} modules.")


if __name__ == "__main__":
    main()
