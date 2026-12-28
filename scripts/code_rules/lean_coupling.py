"""Refuse Lean imports against the direction of the layers, and new routes to private names."""

from __future__ import annotations

from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from itertools import pairwise
import json
from pathlib import Path
import re

from code_rules.hits import Hit
from code_rules.lean import DECLARATION, blanked, spans
from code_rules.source_size import DIVIDED

IMPORT = "wrong-import"
STALE = "stale-import-exception"
UNPLACED = "unplaced-module"
TEST_IMPORT = "proof-imports-test"
PRIVATE = "private-reach"
SHRINKING = (TEST_IMPORT, PRIVATE)
EXCEPTIONS = "scripts/code_rules/import-exceptions.json"

AREAS = {
    "Base": (
        *("Noctium.ArtifactRole", "Noctium.EntryPointHash", "Noctium.Evaluation", "Noctium.Field"),
        *("Noctium.Foreign", "Noctium.Installation", "Noctium.Merkle", "Noctium.PlanFields"),
        *("Noctium.RustBinding", "Noctium.ScalarPolicy", "Noctium.StateLayout", "Noctium.Target"),
        "Noctium.TypeScriptBinding",
    ),
    "IR": (
        *("Noctium.CallContinuations", "Noctium.Core", "Noctium.Disclosure", "Noctium.IR"),
        *("Noctium.ExpressionNames", "Noctium.GuardedExpression", "Noctium.NativeExpression"),
        *("Noctium.Types", "Noctium.Wire"),
    ),
    "Semantics": ("Noctium.Claim", "Noctium.Migration", "Noctium.Passes", "Noctium.Semantics"),
    "Helpers": (
        *("Noctium.AddressRole", "Noctium.ComponentDisclosure", "Noctium.Control"),
        *("Noctium.Crypto", "Noctium.Helpers", "Noctium.Midnight", "Noctium.Modules"),
        "Noctium.ShieldedBurn",
    ),
    "Backend": ("Noctium.Backend",),
    "Witness": ("Noctium.Witness",),
    "Authoring": ("Noctium.Authoring",),
    "Frontend": ("Noctium.Frontend",),
    "Compiler": ("Noctium.Cli", "Noctium.Compiler", "Noctium.Testing"),
    "Verification": ("Noctium.Verification",),
}
AUDIT = "Noctium.Verification"
LIBRARY = "Noctium"
FRONTEND_UMBRELLA = "Noctium.Frontend"
PROGRAMS = ("proofs", "tests", "examples", "scripts")


@dataclass(frozen=True)
class Direction:
    """An importing group, what it must not import, and the reason."""

    sources: tuple[str, ...]
    refused: tuple[str, ...]
    reason: str


DIRECTIONS = (
    Direction(("library",), PROGRAMS, "the library needs no proof, test, example or script"),
    Direction(
        ("Backend",),
        ("Helpers", "Witness", "Frontend", "Authoring", "Compiler", "root"),
        "the back end reads only the IR and its meaning",
    ),
    Direction(
        ("examples",), ("proofs", "tests", "scripts"), "an example needs no proof, test or script"
    ),
    Direction(
        ("audit", *(area for area in AREAS if area != "Verification")),
        ("Verification",),
        "no compiler module needs a proof",
    ),
    Direction(
        ("Verification",),
        ("Compiler", "Frontend", "Authoring", "Witness", "root"),
        "a library proof needs no front end",
    ),
    Direction(("IR",), ("Semantics",), "the IR does not know its evaluator"),
    Direction(
        ("IR", "Semantics", "Helpers", "Witness", "Frontend", "Authoring"),
        ("Backend",),
        "what comes before the back end does not know it",
    ),
    Direction(("Frontend",), ("Authoring",), "the authoring forms build on the front end"),
)

PART = r"(?:«[^»\n]+»|[^\W\d][\w'!?]*)"
NAME = rf"{PART}(?:\.(?:{PART}|\d+))*"
HEADER_WORD = re.compile(r"\s*(?:module|prelude)\b(?!\s*\.)")
IMPORT_LINE = re.compile(
    r"\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?"
    rf"(?P<module>{NAME})"
)
IMPORT_ALL = re.compile(r"\bimport\s+all\s")
PRIVATE_API = re.compile(
    r"(?<![\w'])(?:mkPrivateName\w*|privateToUserName\?|openPrivate|_private(?=\.))(?![\w'])"
)
NAME_SEARCH = re.compile(r"\.constants\b")
ACCESS_COMMAND = re.compile(
    r'\b(?:elab|macro|syntax)\b(?::\w+)?\s*(?:\(name\s*:=[^)]*\)\s*)?"\s*(?P<token>[^"\s]+)\s*"'
    r"(?:\s*\w+\s*:\s*ident(?P<many>\+?))?"
)


def module_name(path: str) -> str:
    """Return the Lean module of a source path."""
    return path.removesuffix(".lean").replace("/", ".")


def plain(text: str) -> str:
    """Blank the comments and the strings, and keep quoted names."""
    return blanked(text, [span for span in spans(text) if text[span.start] != "«"])


def imports(text: str) -> list[tuple[int, str]]:
    """Return the line and the module of each import in the header of a Lean source."""
    code, position, found = plain(text), 0, []
    while word := HEADER_WORD.match(code, position):
        position = word.end()
    while line := IMPORT_LINE.match(code, position):
        position = line.end()
        module = line["module"].replace("«", "").replace("»", "")
        found.append((code.count("\n", 0, line.start("module")) + 1, module))
    return found


def area(module: str) -> str | None:
    """Return the area of a module, or None when it is no project module or has no place."""
    if module == LIBRARY:
        return "root"
    if module.split(".")[0] in PROGRAMS:
        return module.split(".")[0]
    for name, owners in AREAS.items():
        if module.startswith(tuple(f"{owner}." for owner in owners)) or module in owners:
            return "audit" if module == AUDIT else name
    return None


def broken_directions(source: str, target: str) -> list[str]:
    """Return the reason of each direction that an import breaks."""
    if source == FRONTEND_UMBRELLA and area(target) == "Authoring":
        return []
    groups = {area(source)} | ({"library"} if source.split(".")[0] == LIBRARY else set())
    return [
        rule.reason
        for rule in DIRECTIONS
        if groups & set(rule.sources) and area(target) in rule.refused
    ]


def import_exceptions(root: Path) -> dict[str, list[str]]:
    """Return the imports that may stay until their repair, by file."""
    path = root / EXCEPTIONS
    return json.loads(path.read_text()) if path.is_file() else {}


def import_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each import against the direction, each proof on a test and each stale exception."""
    listed = import_exceptions(root).items()
    excused = {(path, module) for path, modules in listed for module in modules}
    used = set()
    for path in files:
        source = module_name(path)
        if source.startswith(f"{LIBRARY}.") and area(source) is None:
            yield Hit(UNPLACED, path, 1, f"{source} has no area")
        for line, target in imports((root / path).read_text()):
            if source.startswith("proofs.") and area(target) in ("tests", "scripts"):
                yield Hit(TEST_IMPORT, path, line, f"import {target}")
            reasons = broken_directions(source, target)
            if reasons and (path, target) in excused:
                used.add((path, target))
            elif reasons:
                yield Hit(IMPORT, path, line, f"import {target}: {reasons[0]}")
    for path, target in sorted(excused - used):
        yield Hit(STALE, EXCEPTIONS, 1, f"{path} -> {target}")


def bodies(text: str, code: str) -> Iterator[tuple[str, str]]:
    """Yield the source and the blanked source of each top-level declaration."""
    starts = [found.start() for found in DECLARATION.finditer(code) if not found[0][0].isspace()]
    for start, end in pairwise([*starts, len(code)]):
        yield text[start:end], code[start:end]


def access_commands(text: str, code: str) -> Iterator[tuple[str, str | None, bool]]:
    """Yield token, argument form and scope of each command that opens a private name."""
    for source, body in bodies(text, code):
        command = ACCESS_COMMAND.search(source)
        if command and (PRIVATE_API.search(body) or NAME_SEARCH.search(body)):
            yield command["token"], command["many"], source.lstrip().startswith("local")


def command_pattern(token: str, many: str | None) -> re.Pattern[str]:
    """Match a use of an access command with the names that it opens."""
    more = rf"(?:[ \t]*\n?[ \t]+{NAME})*" if many else ""
    names = "" if many is None else rf"\s*(?P<names>{NAME}{more})"
    return re.compile(rf"(?<![\w'.%]){re.escape(token)}(?![\w'%]){names}")


def private_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each private name that a file opens once, and each place that builds such a name."""
    sources = {path: (root / path).read_text() for path in files}
    shared: dict[str, str | None] = {}
    local: dict[str, dict[str, str | None]] = {}
    codes = {}
    for path, text in sources.items():
        if PRIVATE_API.search(text) or NAME_SEARCH.search(text) or IMPORT_ALL.search(text):
            codes[path] = plain(text)
            for token, many, inside in access_commands(text, codes[path]):
                (local.setdefault(path, {}) if inside else shared)[token] = many
    for path, text in sources.items():
        commands = shared | local.get(path, {})
        if path not in codes and not any(token in text for token in commands):
            continue
        code = codes.get(path) or plain(text)
        yield from places(path, code, commands)


def places(path: str, code: str, commands: Mapping[str, str | None]) -> Iterator[Hit]:
    """Report the routes to private names in one file without its comments and strings."""
    patterns = [PRIVATE_API, IMPORT_ALL] + ([] if path.startswith("scripts/") else [NAME_SEARCH])
    for pattern in patterns:
        for found in pattern.finditer(code):
            yield Hit(PRIVATE, path, code.count("\n", 0, found.start()) + 1, found[0].strip())
    for token, many in sorted(commands.items()):
        seen = set()
        for found in command_pattern(token, many).finditer(code):
            for name in [""] if many is None else re.findall(NAME, found["names"]):
                if name not in seen:
                    seen.add(name)
                    line = code.count("\n", 0, found.start()) + 1
                    yield Hit(PRIVATE, path, line, f"{token} {name}".strip())


def coupling_hits(root: Path, files: list[str]) -> list[Hit]:
    """Report every Lean import and private name that ties two areas together."""
    lean = [path for path in files if path.endswith(".lean")]
    return [*import_hits(root, lean), *private_hits(root, lean)]


def added_exceptions(before: str, now: str) -> list[str]:
    """Describe each import exception that the merge base does not have."""
    known = {(path, module) for path, modules in json.loads(before).items() for module in modules}
    return [
        f"{EXCEPTIONS}: {path} -> {module} is new since the merge base. The list may only shrink."
        for path, modules in json.loads(now).items()
        for module in modules
        if (path, module) not in known
    ]


def raised_counts(
    before: Mapping[str, Mapping[str, int]],
    now: Mapping[str, Mapping[str, int]],
    divided: Mapping[str, list[str]],
) -> list[str]:
    """Describe each count of a shrinking rule that the merge base does not allow.

    A new path is allowed only as a named part of a file that the base lists for the rule. What is
    left of that file and all its named parts must together not count more than the file did.
    """
    problems = []
    for rule in SHRINKING:
        old = {path: rules[rule] for path, rules in before.items() if rule in rules}
        new = {path: rules[rule] for path, rules in now.items() if rule in rules}
        owners = {part: source for source, parts in divided.items() for part in parts}
        sums = dict.fromkeys(old, 0)
        for path, count in sorted(new.items()):
            source = path if path in old else owners.get(path)
            if source in sums:
                sums[source] += count
            else:
                problems.append(
                    f"{path}: a new file may not join the list for {rule}. Only a part that "
                    f"{DIVIDED} names may, when the merge base lists the divided file."
                )
        problems += [
            f"{path}: {rule} listed at {total}, {old[path]} at the merge base."
            for path, total in sums.items()
            if total > old[path]
        ]
    return problems
