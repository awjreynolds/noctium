"""Compare the pages for new readers with the sources that they describe."""

import fnmatch
from functools import cache
import glob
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
RECORDED_COMPARISON = "docs/development/private-claim-lowering-proofs.md"
CALL_SCRIPT = "bash scripts/proofs/replay-effect-calls.sh"
LIBRARY_COMMANDS = (
    "lake build Noctium.Verification.ShippedCertificate",
    f"lake env lean {LIBRARY_LIST}",
)
TOKEN_THEOREM = "OpenZeppelinPort.ConfidentialTokenNative.iff_source"
SCALAR_THEOREM = "Noctium.Verification.ShippedCertificate.checked_bytes_accepted_iff"
AXIOM_LISTS = {
    "Noctium.EffectCall.iff_source": (CALL_LIST, "iff_source"),
    "Noctium.EffectCall.iff_source_at": ("tests/EffectCallTime.lean", "iff_source_at"),
    "Noctium.EffectCall.iff_source_in": (CALL_LIST, "iff_source_in"),
    "Noctium.HelperCalls.bytes_follow_helper": (CALL_LIST, "HelperCalls.bytes_follow_helper"),
    TOKEN_THEOREM: (TOKEN_SCRIPT, "ConfidentialTokenNative.iff_source"),
    SCALAR_THEOREM: (LIBRARY_LIST, SCALAR_THEOREM),
    "Noctium.Compile.written_circuits": (LIBRARY_LIST, "Noctium.Compile.written_circuits"),
    "Noctium.Passes.pruneEntrypoint_run": (LIBRARY_LIST, "Noctium.Passes.pruneEntrypoint_run"),
}
SECTIONS = (
    ("Noctium.EffectCall.iff_source", (CALL_SCRIPT,)),
    ("Noctium.HelperCalls.bytes_follow_helper", (CALL_SCRIPT,)),
    (TOKEN_THEOREM, (f"bash {TOKEN_SCRIPT}",)),
    (SCALAR_THEOREM, ("bash scripts/proofs/replay-shipped-operations.sh", *LIBRARY_COMMANDS)),
    ("Noctium.Passes.pruneEntrypoint_run", LIBRARY_COMMANDS),
)
SCALAR_PREMISES = {"CanonicalInputs", "AdmittedState", "HashAgreement"}
SCALAR_OUTCOME = (
    "Both sides have the same next state and the same returned values. "
    "Unlike the first theorem, it does not compare events or the transcript."
)
ABSOLUTE = re.compile(
    r"\b(?:nobody|no ?one|never|cannot|impossible|inputs do not share|no two)\b", re.IGNORECASE
)
ATTACK = "too much work for any real attacker, under Midnight's assumptions"
RULES = "proofs/ConfidentialTokenNativeLocate.lean"
WITHOUT_RULE = {
    "`<`": "ult",
    "`<=`": "ult",
    "`boolNot`": "boolXor",
    "`boolOr`": "boolOr",
    "`boolXor`": "boolXor",
}
TRUST_WORDS = 920
TESTING = "docs/guide/testing.md"
DISHONEST = "runtime/src/bin/noctium-replay/dishonest.rs"
BYTES = "docs/guide/limits.md"
BYTE_CASES = "tests/compact/serialization-v0.json"
SAME_BYTES = "`true` and the `UInt 8` value 1 give the same bytes."
CI, NATIVE_PROOFS = ".github/workflows/ci.yml", ".github/workflows/native-proofs.yml"
BY_HAND = "A person starts the long proof replays, the real proofs and the network runs."
REPORT = "scripts/project-report.ts"
STATED = (
    ("docs/guide/proof.md", "unsigned and Native arithmetic without `inv`,",
     "Noctium/Verification/EntryValues.lean", r"theorem value_inv\b", False),
    ("docs/guide/proof.md", "comparisons, casts and arithmetic without `inv`,",
     "Noctium/Verification/EntryAcceptTactic.lean", r"``Expr\.inv\b", False),
    (TESTING, "Only a failed `sequences` test still replays the short list of calls",
     "Noctium/Testing.lean", r"failureReplay := if evidence\.shortSequence\.isEmpty", True),
    ("docs/guide/audit.md", "It does not look up earlier revisions,", REPORT,
     r"verifyReport\(deployment\.address, deployment\.revisions\.at\(-1\)\.authority, bundles\)",
     True),
    ("docs/guide/audit.md", "With one it downloads missing proving parameters, "
     "unless you set `NOCTIUM_OFFLINE=1`.", REPORT, r"await installedParameters\(\)", True),
    (TRUST, BY_HAND, CI,
     r"\n  assurance:\n    name: .*\n    if: github\.event_name == 'workflow_dispatch'\n", True),
    (TRUST, BY_HAND, NATIVE_PROOFS, r"\non:\n  workflow_dispatch:\n\n", True),
)
LONG_PAGES = {"docs", "examples", "scripts"}
PARTS = "## What is in this directory\n"
AUTHOR_SOURCES = (
    "docs/guide/*.md",
    "examples/**/*.lean",
    "tests/exercises/**/*.lean",
    "tests/guide-cases/*",
)
FRONTEND_ALONE = re.compile(r"^import Noctium\.Frontend[ \t]*$", re.MULTILINE)
RECORDED_SOURCES = {
    "examples/AggregateSerialization.lean",
    "examples/BoundedScalars.lean",
    "examples/EligibilityEscrow.lean",
    "examples/EligibilityEscrowComposition.lean",
    "examples/PrivateClaim.lean",
    "examples/PrivateStateCounter.lean",
    "examples/ScalarCellTranscript.lean",
    "examples/ScalarSerialization.lean",
    "examples/StandardEvents.lean",
    "examples/midnight/Counter.lean",
    "examples/openzeppelin/ConfidentialToken.lean",
    "examples/openzeppelin/ConfidentialTokenComposition.lean",
    "examples/openzeppelin/PublicSupply.lean",
    "tests/exercises/start/Terms.lean",
}
INDEX_LINES = 25
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAMED = re.compile(r"\[`([\w.]+)`\]\(([^)#\s]+\.lean)(?:#[^)\s]*)?\)")
BLOCK = re.compile(r"^```lean\n(.*?)\n```$", re.MULTILINE | re.DOTALL)
LEAN_FILE = re.compile(r"\]\(([^)#\s]+\.lean)\)")
KIND = r"^(theorem|def|structure|inductive|abbrev) {}(?![\w.])"
SVG = "{http://www.w3.org/2000/svg}"
CHECK_USERS = {
    (): "The compiler does not run this check today.",
    ("Noctium/Cli.lean",): "noctium compile does not run this check. noctium test runs it.",
}


@cache
def lean_text(path):
    return path.read_text()


def lean(root, file):
    """Read a source of the library or the proofs once, by its real place."""
    return lean_text((root / file).resolve())


@cache
def proof_imports(path):
    return re.findall(r"^import proofs\.(\w+)", lean_text(path), re.MULTILINE)


def linked(page, target):
    return posixpath.normpath(posixpath.join(posixpath.dirname(page), target))


def qualified(source, name):
    spaces = re.findall(r"^namespace ([\w.]+)$", source, re.MULTILINE)
    candidates = {f"{space}.{name}" for space in spaces} & AXIOM_LISTS.keys()
    return next(iter(candidates)) if len(candidates) == 1 else ""


def unlisted(root, file, name):
    """Name the list that must check the axioms of a theorem and leaves it out."""
    full = qualified(lean(root, file), name)
    if full not in AXIOM_LISTS:
        return ["the table of axiom lists"]
    place, spelled = AXIOM_LISTS[full]
    text = (root / place).read_text()
    return [] if re.search(rf"``{re.escape(spelled)}(?![\w.])", text) else [place]


def declaration_errors(root, page):
    text = (root / page).read_text()
    errors, places = [], {}
    for name, target in NAMED.findall(text):
        file = linked(page, target)
        found = re.search(KIND.format(re.escape(name)), lean(root, file), re.MULTILINE)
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
        if not any(wanted in "\n" + lean(root, file) for file in files):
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
    if "whose published ledger instructions also run from the given state" not in text:
        errors.append(f"{COMPILER}: an accepted call also needs its ledger instructions to run")
    line = re.search(r"The check has no rule for ([^.\n]+)\.", text)
    if set(re.findall(r"`[^`]+`", line[1]) if line else []) != without_rule(root):
        errors.append(f"{COMPILER}: the check has no rule for {sorted(without_rule(root))}")
    return errors


def without_rule(root):
    rules = lean(root, RULES)
    return {
        spelled
        for spelled, form in WITHOUT_RULE.items()
        if not re.search(rf"\| _, \.{form}\b", rules)
    }


def replayed(root):
    """Count the entrypoints of the loop that runs `check` and of the one that runs `checkIn`."""
    replay = (root / CALL_LIST).read_text()
    entries = re.search(r"from do\n  let some directory(.*?)\n  for name in ", replay, re.DOTALL)
    loops = re.split(r"^  for \(file, operation\) in ", entries[1], flags=re.MULTILINE)[1:]
    count = {}
    for loop in loops:
        call = re.search(
            r'replay directory \(file \+\+ "\.zkir"\) operation( checkIn)?$', loop, re.MULTILINE
        )
        kind = "weaker" if call[1] else "main"
        count[kind] = count.get(kind, 0) + len(re.findall(r'\("[A-Z][\w.]+\.\w+",', loop))
    return count


def check_status_errors(root, page):
    text = (root / page).read_text()
    errors = []
    count = replayed(root)
    numbers = re.findall(r"on (\d+) entrypoints", text)
    if numbers != [str(count["main"])] or count["weaker"] != 2 or " two more" not in text:
        errors.append(f"{page}: the replay runs the check on {count}")
    if re.findall(r"^theorem (\w+)", "\n".join(BLOCK.findall(text)), re.MULTILINE) != [
        "iff_source"
    ]:
        errors.append(f"{page}: give the statement of iff_source once")
    users = compiler_users((root / "Noctium").resolve())
    if CHECK_USERS.get(tuple(users), "\0") not in text:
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
        "ledger": re.search(r"rs at ([0-9a-f]{7})\b", (root / MACHINE).read_text())[1],
        "zkir": re.search(
            r"compared the model with ZKIR [\w.-]+, revision `([0-9a-f]{7})",
            (root / RECORDED_COMPARISON).read_text(),
        )[1],
    }
    errors = []
    for name, commit in read.items():
        built, tag = releases[name]["commit"][:7], releases[name]["tag"]
        package = f"`midnight-{name}` at"
        if f"| {package} `{commit}` | {package} `{built}`, tag `{tag}` |" not in text:
            errors.append(f"{TRUST}: {name} model {commit}, build {built} {tag}")
        if set(re.findall(rf'midnight-{name}", tag = "([^"]+)"', cargo)) != {tag}:
            errors.append(f"{TRUST}: runtime/Cargo.toml does not use only {tag}")
    for name, sentence in (
        ("ledger", "The two ledger commits differ."),
        ("zkir", "The two ZKIR commits differ."),
    ):
        if (sentence in text) != (read[name] != releases[name]["commit"][:7]):
            errors.append(f"{TRUST}: say whether the two {name} commits differ")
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


def workflow_steps(root):
    """The command lines of the workflows, without names, settings and comments."""
    text = "\n".join((root / name).read_text() for name in WORKFLOWS)
    single = re.findall(r"^ +(?:- )?run: ([^|\n].*)$", text, re.MULTILINE)
    blocks = re.findall(r"^( +)(?:- )?run: \|\n((?:\1 +.*\n|\n)+)", text, re.MULTILINE)
    return [*single, *(line.strip() for _, block in blocks for line in block.splitlines())]


def section_errors(root, section, theorem, commands, steps):
    title = f"{THEOREMS}: {section.splitlines()[0]}"
    name, target = NAMED.search(section).groups()
    source = lean(root, linked(THEOREMS, target))
    blocks = BLOCK.findall(section)
    errors = []
    if qualified(source, name) != theorem:
        errors.append(f"{title}: the theorem must be {theorem}")
    if (
        len(blocks) != 1
        or not re.match(rf"theorem {re.escape(name)}\b", blocks[0])
        or f"\n{blocks[0]} :=" not in source
    ):
        errors.append(f"{title}: one statement, as in {target}")
    shown = re.findall(r"^```sh\n(.*?)\n```$", section, re.MULTILINE | re.DOTALL)
    if [line for block in shown for line in block.splitlines()] != list(commands):
        errors.append(f"{title}: the commands must be {commands}")
    return errors + [
        f"{title}: no workflow step runs {line}" for line in commands if line not in steps
    ]


def scalar_errors(section):
    errors = []
    says = re.search(r"\*\*Says\*\*: ([^\n]+)", section)[1]
    if not says.endswith(SCALAR_OUTCOME) or re.search(
        r"event|transcript|outcome", says.removesuffix(SCALAR_OUTCOME)
    ):
        errors.append(f"{THEOREMS}: scalar state: the outcome is the next state and the values")
    assumes = section.partition("**Assumes**")[2]
    if {name for name, _ in NAMED.findall(assumes)} != SCALAR_PREMISES:
        errors.append(f"{THEOREMS}: scalar state: link the premises {sorted(SCALAR_PREMISES)}")
    if "starts with no events, mints or coin claims" not in assumes:
        errors.append(f"{THEOREMS}: scalar state: name the limits of the first state")
    return errors


def theorem_errors(root):
    """Bind each section to one theorem, its statement and the workflow steps that check it."""
    text = (root / THEOREMS).read_text()
    sections = re.split(r"^## (?=\d)", text, flags=re.MULTILINE)[1:]
    if len(sections) != len(SECTIONS):
        return [f"{THEOREMS}: five theorems, not {len(sections)}"]
    steps = workflow_steps(root)
    errors = scalar_errors(sections[3])
    for section, (theorem, commands) in zip(sections, SECTIONS):
        errors += section_errors(root, section, theorem, commands, steps)
    job = (root / WORKFLOWS[0]).read_text().partition("\n  assurance:\n")[2]
    if "scripts/proofs/" in job.partition(LIBRARY_COMMANDS[0])[0]:
        errors.append(f"{THEOREMS}: a replay runs before the library commands")
    return errors


def model_limit_errors(root):
    """Require the missing size limits on each page while the model lacks them, and not after."""
    machine = " ".join((root / MACHINE).read_text().split())
    missing = not all(part in machine for part in (
        "def eqLimit : Nat := 64 ",
        "def logLimit : Nat := 1024 ",
        "if dataSize ≤ logLimit then",
        "if a.serializedSize ≤ eqLimit ∨ b.serializedSize ≤ eqLimit then",
    ))
    errors = []
    for page in (README, TRUST, THEOREMS):
        text = (root / page).read_text()
        said = [
            "two size limits" in text,
            "not yet shown that no accepted contract reaches" in text,
        ]
        if said != [missing] * 2:
            errors.append(f"{page}: say whether the ledger model lacks the two size limits")
        if "under way" in text:
            errors.append(f"{page}: name work that this tree shows, not work under way")
    return errors


def assumption_errors(root):
    """Refuse an absolute claim about the proof system or the hashes."""
    errors = []
    for subject in ("Midnight's proof system", "Hash and curve functions"):
        row = re.search(rf"^\| {subject}.*$", (root / TRUST).read_text(), re.MULTILINE)
        if not row or ABSOLUTE.search(row[0]) or ATTACK not in row[0]:
            errors.append(f"{TRUST}: {subject}: state the limit as work for an attacker")
    return errors


def stated_errors(root):
    """Require a sentence while its source has, or lacks, what the sentence says."""
    errors = []
    for page, sentence, source, pattern, present in STATED:
        holds = bool(re.search(pattern, (root / source).read_text())) == present
        if (sentence in (root / page).read_text()) != holds:
            errors.append(f"{page}: {source} decides this sentence: {sentence}")
    return errors


def untried_errors(root):
    """Compare the reasons that the runner counts without a trial with the rows of the guide."""
    source = (root / DISHONEST).read_text()
    names = dict(re.findall(r'^const (\w+): &str = "([^"]+)";$', source, re.MULTILINE))
    given = re.findall(r'self\.untried\(\s*("[^"]+"|\w+),', source)
    untried = {names.get(reason, reason.strip('"')) for reason in given}
    guide = (root / TESTING).read_text()
    rows = set(re.findall(r"^\| ([^|]+) \| Not tried\.", guide, re.MULTILINE))
    if not untried or rows != untried:
        return [f"{TESTING}: mark as not tried: {sorted(untried)}, not {sorted(rows)}"]
    return []


def byte_errors(root):
    cases = {row["id"]: row for row in json.loads((root / BYTE_CASES).read_text())["cases"]}
    same = cases["boolean/true"]["bytes"] == cases["uint8/1"]["bytes"]
    if (SAME_BYTES in (root / BYTES).read_text()) != same:
        return [f"{BYTES}: say whether two types can share their bytes"]
    return []


def trust_length_errors(root):
    words = len((root / TRUST).read_text().split())
    return [f"{TRUST}: {words} words, at most {TRUST_WORDS}"] if words > TRUST_WORDS else []


@cache
def import_closure(proofs, names):
    pending, found = list(names), set()
    while pending:
        name = pending.pop()
        path = proofs / f"{name}.lean"
        if name not in found and path.is_file():
            found.add(name)
            pending += proof_imports(path.resolve())
    return {f"proofs/{name}.lean" for name in found}


def reached(root, start):
    """Proof files that a script names, with the proof files that those import."""
    names = re.findall(r"\bproofs[/.](\w+)", (root / start).read_text())
    return import_closure(root / "proofs", tuple(sorted(set(names))))


def proof_index_errors(root):
    """Require a declared theorem in each row, from a file that the row's script compiles."""
    page = "proofs/README.md"
    errors = []
    for row in re.findall(r"^\| (?!Subject|---).*$", (root / page).read_text(), re.MULTILINE):
        subject = row.split("|")[1].strip()
        theorem = NAMED.search(row)
        script = re.search(r"\]\(([^)]+\.sh)\)", row)
        if not theorem or not script:
            errors.append(f"{page}: {subject}: name a theorem and its script")
            continue
        file = linked(page, theorem[2])
        kind = re.search(KIND.format(re.escape(theorem[1])), lean(root, file), re.MULTILINE)
        if not kind or kind[1] != "theorem":
            errors.append(f"{page}: {file} has no theorem {theorem[1]}")
        start = linked(page, script[1])
        if not (root / start).is_file() or file not in reached(root, start):
            errors.append(f"{page}: {subject}: the script does not compile {file}")
    return errors


def contribution_errors(root):
    """Require the example operation in each file that a step sends the reader to."""
    text = (root / CONTRIBUTE).read_text()
    steps = re.findall(r"^\| (\d) \| \[[^\]]+\]\(([^)]+)\) \|", text, re.MULTILINE)
    errors = [
        f"{CONTRIBUTE}: step {number}: {file} has no {EXAMPLE_OPERATION}"
        for number, file in steps
        if number != "8" and EXAMPLE_OPERATION not in lean(root, file)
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
    if folder in LONG_PAGES:
        text = text.partition(PARTS)[2].partition("\n## ")[0]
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
    if folder not in LONG_PAGES and len(text.splitlines()) > INDEX_LINES:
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
        else:
            errors += index_errors(
                folder, page.read_text(), children, {f"{name}/" for name in parts}
            )
    return errors


def axiom_policy_errors(root):
    errors = []
    for name in sorted({path for path, _ in AXIOM_LISTS.values()}):
        allowed = re.findall(r"unless \[([^\]]+)\]\.contains", (root / name).read_text())
        if not allowed or any(set(re.findall(r"``([\w.]+)", item)) != AXIOMS for item in allowed):
            errors.append(f"{name}: the allowed axioms differ from the pages")
    return errors


def author_import_errors(root):
    """Require 'import Noctium' in every source that an author copies."""
    found = {
        name
        for pattern in AUTHOR_SOURCES
        for name in glob.glob(pattern, root_dir=root, recursive=True)
        if (root / name).is_file() and FRONTEND_ALONE.search((root / name).read_text())
    }
    return [
        *(f"{name}: write 'import Noctium', the one import for authors"
          for name in sorted(found - RECORDED_SOURCES)),
        *(f"{name}: remove it from RECORDED_SOURCES, it has no old import"
          for name in sorted(RECORDED_SOURCES - found)),
    ]


def errors(root=ROOT):
    return [
        *(error for page in PAGES for error in declaration_errors(root, page)),
        *(error for page in (README, COMPILER) for error in check_status_errors(root, page)),
        *readme_errors(root),
        *version_errors(root),
        *trust_errors(root),
        *theorem_errors(root),
        *assumption_errors(root),
        *stated_errors(root),
        *untried_errors(root),
        *byte_errors(root),
        *trust_length_errors(root),
        *model_limit_errors(root),
        *proof_index_errors(root),
        *contribution_errors(root),
        *compiler_errors(root),
        *axiom_policy_errors(root),
        *author_import_errors(root),
    ]


def main():
    found = [*errors(), *all_index_errors(ROOT, tracked(ROOT))]
    print("\n".join(found) or f"Compared {len(PAGES)} reader pages with their sources")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
