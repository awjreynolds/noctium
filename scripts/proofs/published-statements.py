import argparse
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[2]
SOURCE = "proofs/PublishedStatements.lean"
RECORD = ROOT / "docs/review/published-statements.json"
SOURCES = ROOT / "docs/review/published-sources.txt"
PAGE = ROOT / "docs/proofs.md"
FULL = ROOT / "build/published-definitions.json"
READER = runpy.run_path(str(ROOT / "scripts/check-reader-pages.py"))
IMPORTS = runpy.run_path(str(ROOT / "scripts/lean_imports.py"))
SETTINGS = ("lakefile.lean", "lake-manifest.json", "lean-toolchain")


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


ITEMS = ("Lean's kernel", "Hash and curve functions")
HEADER = "| What you trust | Published theorems that assume it |\n| --- | --- |\n"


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


def with_table(text, rows):
    unknown = {p for row in rows for p in row["premises"]
               if p not in PREMISES and p not in WITHOUT_TRUST_ITEM.get(row["name"], ())}
    if unknown:
        raise ValueError(f"classify new premises before publication: {sorted(unknown)}")
    if text.count(HEADER) != 1:
        raise ValueError(f"{PAGE.name}: the table of the published theorems must stand there once")
    before, _, after = text.partition(HEADER)
    table = re.match(r"(?:[ \t]*\|.*\n)*", after)[0]
    written = ""
    for item in ITEMS:
        uses = [row["name"] for row in rows if item == "Lean's kernel" and row["axioms"]
                or any(PREMISES.get(p) == item for p in row["premises"])]
        written += f"| {item} | {', '.join(f'`{name}`' for name in uses) or 'None'} |\n"
    return before + HEADER + written + after[len(table):]


def unlisted(rows, root=ROOT):
    """Name each theorem of the pages that the list lacks, and each listed one that no page names."""
    names, missing = {row["name"] for row in rows}, []
    for row in (with_namespaces(name, root) for name in published(root)):
        _, short, *spaces = row.split()
        found = names & {short, *(f"{space}.{short}" for space in spaces)}
        names -= found
        missing += [] if found else [short]
    return sorted(missing), sorted(names)


def listed(rows):
    """Return the text of the list: each theorem without the modules that its definitions stand in."""
    kept = [{key: value for key, value in row.items() if key != "modules"} for row in rows]
    return json.dumps({"theorems": kept}, ensure_ascii=False, indent=2) + "\n"


def files_below(root=ROOT):
    """Name every Lean file that the published theorems import, directly or through others."""
    found, waiting = set(), [SOURCE]
    while waiting:
        name = waiting.pop()
        if name in found or not (root / name).is_file():
            continue
        found.add(name)
        waiting += [module.replace(".", "/") + ".lean" for module in IMPORTS["header"]((root / name).read_text())]
    return sorted(found)


def sources(root=ROOT):
    """Return one digest of every file that can change the statement of a published theorem."""
    total = hashlib.sha256()
    for name in [*files_below(root), *SETTINGS]:
        total.update(f"{name} {hashlib.sha256((root / name).read_bytes()).hexdigest()}\n".encode())
    return total.hexdigest() + "\n"


def stale_sources(root=ROOT):
    """Say what to do when a file below the published theorems changed after their last comparison."""
    path = SOURCES.relative_to(ROOT)
    if (root / path).is_file() and (root / path).read_text() == sources(root):
        return None
    modules = [name.removesuffix(".lean").replace("/", ".") for name in files_below(root)]
    return ("A file below the published theorems changed, and nobody compared their statements after that. "
            f"{changed_modules(modules, root, path)}. "
            f"Run python3 -B {Path(__file__).relative_to(ROOT)} --write and commit what it writes. "
            "If a fingerprint changes, say in the pull request what the theorem means now")


def changed_modules(modules, root=ROOT, since=RECORD.relative_to(ROOT)):
    """Name the Lean files of these modules that changed since this file was written last."""
    def git(*arguments):
        return subprocess.run(["git", *arguments], cwd=root, capture_output=True, text=True, check=True).stdout.split()

    if git("rev-parse", "--is-shallow-repository") == ["true"]:
        return "This checkout has no history, so it cannot name the changed files"
    written = git("log", "-1", "--format=%H", "--", str(since))
    if not written:
        return "The list is in no commit yet"
    files = {module.replace(".", "/") + ".lean" for module in modules}
    found = sorted(files & {*git("diff", "--name-only", written[0]), *git("ls-files", "--others", "--exclude-standard")})
    return f"Changed below it since {written[0][:9]}: {', '.join(found) or 'no Lean file, look at the Lean version'}"


def differences(actual, rows, below=changed_modules):
    """Name each theorem that differs from the list, with its text and the files that can be the reason."""
    if actual == listed(rows):
        return
    yield f"{RECORD.name}: published evidence changed\n"
    try:
        old = {r["name"]: r for r in json.loads(actual)["theorems"]}
    except (ValueError, KeyError, TypeError):
        old = {}
    for row in rows:
        if old.pop(row["name"], None) != {key: value for key, value in row.items() if key != "modules"}:
            yield f"changed theorem {row['name']}. {below(row['modules'])}\n"
    yield from (f"removed theorem {name}\n" for name in old)
    yield from difflib.unified_diff(actual.splitlines(True), listed(rows).splitlines(True), RECORD.name, "Lean output", n=1)


def verify(generated, write=False):
    rows = json.loads(generated)["theorems"]
    text = PAGE.read_text()
    page = with_table(text, rows)
    if write:
        RECORD.write_text(listed(rows))
        SOURCES.write_text(sources())
        PAGE.write_text(page)
    else:
        changes = [*differences(RECORD.read_text() if RECORD.exists() else "", rows),
                   *difflib.unified_diff(text.splitlines(True), page.splitlines(True), PAGE.name, "Lean output", n=1)]
        sys.stderr.writelines(changes)
        if changes:
            return 1
    print(f"Published statements: {len(rows)} theorems and their table checked")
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
        print(f"Every definition with its fingerprint: {FULL.relative_to(ROOT)}")
        shutil.copy(output, FULL)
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
