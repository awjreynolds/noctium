"""Compare the pages for new readers with the sources that they describe."""

import fnmatch
from functools import cache
import json
from pathlib import Path
import posixpath
import re
import subprocess
import sys
import xml.etree.ElementTree as ElementTree

ROOT = Path(__file__).resolve().parents[1]
COMPILER = "docs/compiler.md"
PICTURE = "docs/assets/compiler.svg"
README = "README.md"
TRUST = "docs/trust.md"
THEOREMS = "docs/proofs.md"
MACHINE = "proofs/EffectCallMachine.lean"
RELEASES = "midnight-releases.json"
WORKFLOWS = (".github/workflows/ci.yml", ".github/workflows/foundation-source-evidence.yml")
PAGES = (README, COMPILER, TRUST, THEOREMS)
README_WORDS = 600
CONTRIBUTE = "CONTRIBUTING.md"
EXAMPLE_OPERATION = "counterLessThan"
GLOSSARY = "GLOSSARY.md"
TARGET = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
CAPABILITIES = "docs/compatibility/native-220.json"
LIBRARY_LIST = "tests/PublishedTheorems.lean"
CALL_LIST = "scripts/proofs/EffectCallReplay.lean"
TOKEN_SCRIPT = "scripts/proofs/replay-confidential-token-transfer.sh"
REPLAYS = {"scripts/proofs/replay-effect-calls.sh": CALL_LIST, TOKEN_SCRIPT: TOKEN_SCRIPT}
RULES = "proofs/ConfidentialTokenNativeExpression.lean"
WITHOUT_RULE = {
    "`<`": "ult",
    "`<=`": "ult",
    "`boolNot`": "boolXor",
    "`boolOr`": "boolOr",
    "`boolXor`": "boolXor",
}
OPEN_INDEXES = {"docs", "examples"}
INDEX_LINES = 25
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAMED = re.compile(r"\[`([\w.]+)`\]\(([^)#\s]+\.lean)\)")
BLOCK = re.compile(r"^```lean\n(.*?)\n```$", re.MULTILINE | re.DOTALL)
LEAN_FILE = re.compile(r"\]\(([^)#\s]+\.lean)\)")
KIND = r"^(theorem|def|structure|inductive|abbrev) {}(?![\w.])"
SVG = "{http://www.w3.org/2000/svg}"


def linked(page, target):
    return posixpath.normpath(posixpath.join(posixpath.dirname(page), target))


def qualified(source, name):
    spaces = re.findall(r"^namespace ([\w.]+)$", source, re.MULTILINE)
    return ".".join([*spaces, name])


def listed(text, name):
    return any(
        name == found or name.endswith("." + found) for found in re.findall(r"``([\w.]+)", text)
    )


def unlisted(root, file, name):
    """Name the list that must check the axioms of a theorem and leaves it out."""
    full = qualified((root / file).read_text(), name)
    if file.startswith("Noctium/"):
        return [] if listed((root / LIBRARY_LIST).read_text(), full) else [LIBRARY_LIST]
    found = any(listed((root / name).read_text(), full) for name in REPLAYS.values())
    return [] if found else ["every replay script"]


def declaration_errors(root, page):
    text = (root / page).read_text()
    errors, places = [], {}
    for name, target in NAMED.findall(text):
        file = linked(page, target)
        found = re.search(KIND.format(re.escape(name)), (root / file).read_text(), re.MULTILINE)
        if not found:
            errors.append(f"{page}: {file} does not declare {name}")
        elif found[1] == "theorem":
            places.setdefault(name, []).append(file)
            errors += [
                f"{page}: {name} is missing from {place}" for place in unlisted(root, file, name)
            ]
    for block in BLOCK.findall(text):
        name = re.match(r"theorem (\w+)\b", block)
        files = (
            places.get(name[1], [])
            if name
            else [linked(page, target) for target in LEAN_FILE.findall(text)]
        )
        wanted = f"\n{block} :=" if name else f"\n{block}\n"
        if not any(wanted in "\n" + (root / file).read_text() for file in files):
            errors.append(
                f"{page}: this Lean text differs from its source: {block.splitlines()[0]}"
            )
    return errors


def table_stages(text):
    rows = re.findall(r"^\| ([^|]+) \| ([^|]+) \| ([^|]+) \| ([^|]+) \|$", text, re.MULTILINE)
    return [(stage, status) for stage, _, status, _ in rows if stage not in ("Stage", "---")]


def drawn_stages(picture):
    found = []
    for group in ElementTree.fromstring(picture).iter(SVG + "g"):
        name, status = (item.text for item in group.iter(SVG + "text"))
        number = group.get("data-stage")
        if (name, status) != (
            ("" if not number.isdigit() else number + ". ") + group.get("data-name"),
            group.get("data-status"),
        ):
            raise ValueError(f"{PICTURE}: the text of stage {number} differs from its data")
        found.append((name, status))
    return found


@cache
def compiler_users(library):
    return [
        path.relative_to(library.parent).as_posix()
        for path in sorted(library.rglob("*.lean"))
        if "EffectCall" in path.read_text()
    ]


def compiler_errors(root):
    text = (root / COMPILER).read_text()
    errors = []
    if sorted(table_stages(text)) != sorted(drawn_stages((root / PICTURE).read_text())):
        errors.append(f"{COMPILER}: the table and the picture name different stages")
    axioms = re.search(r"uses three axioms.*?: ([^\n]+)$", text, re.MULTILINE)
    if not axioms or set(re.findall(r"`([^`]+)`", axioms[1])) != AXIOMS:
        errors.append(f"{COMPILER}: wrong list of axioms")
    line = re.search(r"The check has no rule for ([^.\n]+)\.", text)
    if set(re.findall(r"`[^`]+`", line[1]) if line else []) != without_rule(root):
        errors.append(f"{COMPILER}: the check has no rule for {sorted(without_rule(root))}")
    return errors


def without_rule(root):
    rules = (root / RULES).read_text()
    return {
        spelled
        for spelled, form in WITHOUT_RULE.items()
        if not re.search(rf"\| _, \.{form}\b", rules)
    }


def replayed(root):
    replay = (root / CALL_LIST).read_text()
    entries = re.search(r"from do\n  let some directory(.*?)\n  for name in ", replay, re.DOTALL)
    return len(re.findall(r'\("[A-Z][\w.]+\.\w+",', entries[1]))


def check_status_errors(root, page):
    text = (root / page).read_text()
    errors = []
    if re.findall(r"on (\d+) entrypoints", text) != [str(replayed(root))]:
        errors.append(f"{page}: the replay checks {replayed(root)} entrypoints")
    users = compiler_users((root / "Noctium").resolve())
    if users or "The compiler does not run this check today." not in text:
        errors.append(f"{page}: say whether the compiler runs the check {users}")
    return errors


def readme_errors(root):
    text = (root / README).read_text()
    errors = []
    if len(text.split()) > README_WORDS:
        errors.append(f"{README}: {len(text.split())} words, at most {README_WORDS}")
    if not text.startswith("# Noctium\n\nNoctium is a compiler"):
        errors.append(f"{README}: say what Noctium is in the first sentence")
    order = "Comparisons with `<` and `<=` are not in it."
    if (order in text) != ({"`<`", "`<=`"} <= without_rule(root)):
        errors.append(f"{README}: say whether the check covers `<` and `<=`")
    rows = [row["status"] for row in json.loads((root / CAPABILITIES).read_text())["rows"]]
    if re.findall(r"(\d+) of \[(\d+) listed", text) != [
        (str(rows.count("accepted")), str(len(rows)))
    ]:
        errors.append(f"{README}: {rows.count('accepted')} of {len(rows)} rows are accepted")
    return errors


def version_errors(root):
    """Refuse a ledger or ZKIR version on a first page that is not the target."""
    target = json.loads((root / TARGET).read_text())
    errors = []
    for page in (README, GLOSSARY):
        text = (root / page).read_text()
        for name, field in (("[Ll]edger", "ledger"), ("ZKIR", "zkir")):
            found = re.findall(rf"\b{name} (?:version )?v?(\d[\w.-]*\w|\d)", text)
            if not found or set(found) != {target[field]}:
                errors.append(f"{page}: {field} must be {target[field]}, not {found}")
    return errors


def trust_errors(root):
    """Compare each model's commit with the build pin and require the page to name a difference."""
    text = (root / TRUST).read_text()
    releases = {
        item["name"]: item for item in json.loads((root / RELEASES).read_text())["releases"]
    }
    cargo = (root / "runtime/Cargo.toml").read_text()
    read = {
        "ledger": re.search(r"rs at ([0-9a-f]{7}):", (root / MACHINE).read_text())[1],
        "zkir": json.loads((root / TARGET).read_text())["nativeSource"]["revision"][:7],
    }
    errors = []
    for name, commit in read.items():
        built, tag = releases[name]["commit"][:7], releases[name]["tag"]
        package = f"`midnight-{name}` at"
        if f"| {package} `{commit}` | {package} `{built}`, tag `{tag}` |" not in text:
            errors.append(f"{TRUST}: {name} model {commit}, build {built} {tag}")
        if set(re.findall(rf'midnight-{name}", tag = "([^"]+)"', cargo)) != {tag}:
            errors.append(f"{TRUST}: runtime/Cargo.toml does not use only {tag}")
    if ("The two ledger commits differ." in text) != (
        read["ledger"] != releases["ledger"]["commit"][:7]
    ):
        errors.append(f"{TRUST}: say whether the two ledger commits differ")
    lean = (root / "lean-toolchain").read_text().strip().rpartition(":v")[2]
    if f"| Lean's kernel, {lean} |" not in text:
        errors.append(f"{TRUST}: the build uses Lean {lean}")
    node = releases["node"]["ledger"]
    if f"The local node uses ledger {node}, not the target version." not in text:
        errors.append(f"{TRUST}: the local node uses ledger {node}")
    for page in (TRUST, THEOREMS):
        lines = [line for line in (root / page).read_text().splitlines() if "axioms" in line]
        if len(lines) != 1 or set(re.findall(r"`([^`]+)`", lines[0])) != AXIOMS:
            errors.append(f"{page}: wrong list of axioms")
    return errors


def theorem_errors(root):
    """Require a workflow command for each theorem, from the script that checks its axioms."""
    sections = re.split(r"^## (?=\d)", (root / THEOREMS).read_text(), flags=re.MULTILINE)[1:]
    workflows = "".join((root / name).read_text() for name in WORKFLOWS)
    errors = []
    for section in sections:
        title = section.splitlines()[0]
        name, target = NAMED.search(section).groups()
        file = linked(THEOREMS, target)
        full = qualified((root / file).read_text(), name)
        commands = "\n".join(re.findall(r"^```sh\n(.*?)\n```$", section, re.MULTILINE | re.DOTALL))
        used = (
            [LIBRARY_LIST]
            if file.startswith("Noctium/")
            else [
                script
                for script, list_ in REPLAYS.items()
                if listed((root / list_).read_text(), full)
            ]
        )
        if not any(script in commands for script in used):
            errors.append(f"{THEOREMS}: {title}: the command must run {used}")
        errors += [
            f"{THEOREMS}: {title}: no workflow runs {word}"
            for word in commands.split()
            if "/" in word and word not in workflows
        ]
    if len(sections) != 5:
        errors.append(f"{THEOREMS}: five theorems, not {len(sections)}")
    return errors


def contribution_errors(root):
    """Require the example operation in each file that a step sends the reader to."""
    text = (root / CONTRIBUTE).read_text()
    steps = re.findall(r"^\| (\d) \| \[[^\]]+\]\(([^)]+)\) \|", text, re.MULTILINE)
    errors = [
        f"{CONTRIBUTE}: step {number}: {file} has no {EXAMPLE_OPERATION}"
        for number, file in steps
        if number != "8" and EXAMPLE_OPERATION not in (root / file).read_text()
    ]
    if [number for number, _ in steps] != list("12345678"):
        errors.append(f"{CONTRIBUTE}: eight numbered steps for an operation")
    order = re.findall(r"^## (.+)$", text, re.MULTILINE)
    if order[:5] != ["Build", "Test", "Development checks", "Add an operation", "Send a change"]:
        errors.append(f"{CONTRIBUTE}: a person's steps come first")
    return errors


def index_errors(folder, text, children, folders):
    """Require each part of a directory by name, or a file by a pattern with letters in it."""
    page = f"{folder}/README.md"
    links = re.findall(r"\[`([^`]+)`\]\([^)]+\)", text)
    plain = re.findall(r"`([^`\n]+)`", re.sub(r"\[`?[^\]]+`?\]\([^)]+\)", "", text))
    names = {
        name
        for name in [*links, *plain]
        if " " not in name and re.fullmatch(r"\*|[\w*.-]+/|[\w*-][\w*.-]*[.*][\w*.-]*", name)
    }
    errors = [
        f"{page}: {name} is no part of {folder}"
        for name in sorted(names)
        if not (fnmatch.filter(children, name) or name in folders)
    ]
    errors += [
        f"{page}: {name} matches every file"
        for name in sorted(names)
        if "*" in name and not re.search(r"\w", name)
    ]
    named = {
        child
        for name in names
        for child in fnmatch.filter(children, name)
        if not child.endswith("/") or child == name
    }
    errors += [
        f"{page}: {child} is not listed"
        for child in sorted(set(children) - named)
        if child not in ("README.md", ".gitignore")
    ]
    if len(text.splitlines()) > INDEX_LINES:
        errors.append(f"{page}: more than {INDEX_LINES} lines")
    return errors


def tracked(root):
    listed = subprocess.run(
        ["git", "ls-files", "-z"], cwd=root, capture_output=True, text=True, check=True
    )
    return [name for name in listed.stdout.split("\0") if name]


def all_index_errors(root, names):
    parts = {}
    for name in names:
        folder, _, rest = name.partition("/")
        if rest and not folder.startswith("."):
            parts.setdefault(folder, set()).add(re.sub(r"/.*", "/", rest))
    errors = []
    for folder, children in sorted(parts.items()):
        page = root / folder / "README.md"
        if not page.is_file():
            errors.append(f"{folder}: no README.md")
        elif folder not in OPEN_INDEXES:
            errors += index_errors(
                folder, page.read_text(), children, {f"{name}/" for name in parts}
            )
    return errors


def axiom_policy_errors(root):
    errors = []
    for name in (LIBRARY_LIST, *REPLAYS.values()):
        allowed = re.findall(r"unless \[([^\]]+)\]\.contains", (root / name).read_text())
        if not allowed or any(set(re.findall(r"``([\w.]+)", item)) != AXIOMS for item in allowed):
            errors.append(f"{name}: the allowed axioms differ from the pages")
    return errors


def errors(root=ROOT):
    return [
        *(error for page in PAGES for error in declaration_errors(root, page)),
        *(error for page in (README, COMPILER) for error in check_status_errors(root, page)),
        *readme_errors(root),
        *version_errors(root),
        *trust_errors(root),
        *theorem_errors(root),
        *contribution_errors(root),
        *compiler_errors(root),
        *axiom_policy_errors(root),
    ]


def main():
    found = [*errors(), *all_index_errors(ROOT, tracked(ROOT))]
    print("\n".join(found) or f"Compared {len(PAGES)} reader pages with their sources")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
