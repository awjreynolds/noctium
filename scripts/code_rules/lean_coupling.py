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
from code_rules.sources import ToolError
from lean_imports import read as read_imports

IMPORT = "wrong-import"
STALE = "stale-import-exception"
UNPLACED = "unplaced-module"
TEST_IMPORT = "proof-imports-test"
PRIVATE = "private-reach"
SHRINKING = (TEST_IMPORT, PRIVATE)
EXCEPTIONS = "scripts/code_rules/import-exceptions.json"

AREAS = {
    "Base": (
        *("Noctium.ArtifactRole", "Noctium.AsciiNames", "Noctium.EntryPointHash"),
        *("Noctium.Evaluation", "Noctium.Field"),
        *("Noctium.Foreign", "Noctium.Installation", "Noctium.Merkle", "Noctium.PlanFields"),
        *("Noctium.RustBinding", "Noctium.ScalarPolicy", "Noctium.StateLayout", "Noctium.Target"),
        "Noctium.TypeScriptBinding",
    ),
    "IR": (
        *("Noctium.CallContinuations", "Noctium.Core", "Noctium.Disclosure", "Noctium.IR"),
        *("Noctium.ExpressionNames", "Noctium.GuardedExpression", "Noctium.NativeExpression"),
        *("Noctium.Types", "Noctium.Wire", "Noctium.Limits"),
    ),
    "Semantics": ("Noctium.Claim", "Noctium.Migration", "Noctium.Passes", "Noctium.Semantics"),
    "Helpers": (
        *("Noctium.AddressRole", "Noctium.ComponentDisclosure", "Noctium.Control"),
        *("Noctium.Crypto", "Noctium.Helpers", "Noctium.Midnight", "Noctium.Modules"),
        "Noctium.ShieldedBurn",
    ),
    "Backend": ("Noctium.Backend", "Noctium.Zkir.Row"),
    "Witness": ("Noctium.Witness",),
    "Authoring": ("Noctium.Authoring",),
    "Frontend": ("Noctium.Frontend",),
    "Compiler": ("Noctium.Cli", "Noctium.Compile", "Noctium.Compiler", "Noctium.Testing"),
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
        ("Backend", "Compiler"),
        "what comes before the back end does not know it",
    ),
    Direction(("Frontend",), ("Authoring",), "the authoring forms build on the front end"),
)

LETTER = (
    r"a-zA-Z_\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9\u03ca-\u03fb"
    r"\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
)
REST = rf"{LETTER}0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
PART = rf"(?:«[^»\n]+»|[{LETTER}][{REST}]*)"
NAME = rf"{PART}(?:\.{PART})*"
START, STOP = rf"(?<![{REST}»])", rf"(?![{REST}])"
COMMAND_WORDS = frozenset(
    "add_decl_doc attribute axiom binder_predicate builtin_initialize class declare_syntax_cat def "
    "deriving elab elab_rules end example export abbrev import in include inductive infix infixl "
    "infixr init_quot initialize instance lemma local macro macro_rules meta mutual namespace "
    "noncomputable nonrec notation omit opaque open partial postfix prefix private protected public "
    "register_builtin_option register_option register_simp_attr run_cmd run_elab run_meta scoped "
    "section seal set_option structure syntax theorem universe unlock_limits unsafe unseal variable".split()
)
PROJECT_COMMAND = re.compile(r"noctium_\w+")
HEADER_WORD = re.compile(r"\s*(?:module|prelude)(?=\s|\Z)")
IMPORT_START = re.compile(rf"\s*(?:(?:public|private|meta)\s+)*import{STOP}")
IMPORT_LINE = re.compile(rf"{IMPORT_START.pattern}\s+(?:all\s+)?(?P<module>{NAME})(?=\s|\Z)")
IMPORT_ALL = re.compile(r"\bimport\s+all\s")
PRIVATE_API = re.compile(
    rf"{START}(?:mkPrivateName|mkPrivateNameCore|privateToUserName\?|privateHeader|openPrivate){STOP}"
    rf"|{START}(?<!\.)_private(?=\.)"
)
ENVIRONMENT_NAME = re.compile(
    rf"{START}(?P<read>{PART})\s*←\s*(?:{PART}\.)*(?:getEnv|importModules){STOP}"
    rf"|(?P<typed>{PART}(?:\s+{PART})*)\s*:\s*(?:Lean\.)?Environment{STOP}"
)
ENVIRONMENT = re.compile(r"\.\s*(?:constants|moduleData)")
NAME_SEARCH = (
    r"getEnv\s*\)\s*(?:\|>\s*)?\.constants",
    r"Environment\.constants",
    r"\.constants\s*\.\s*(?:map₁|map₂|foldStage2)",
    r"\.header\s*\.\s*moduleData",
)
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


def import_lines(path: str, text: str) -> dict[str, int]:
    """Locate header names for diagnostics and refuse a truncated import."""
    code, position, found = plain(text), 0, {}
    while word := HEADER_WORD.match(code, position):
        position = word.end()
    while line := IMPORT_LINE.match(code, position):
        position = line.end()
        module = line["module"].replace("«", "").replace("»", "")
        if module != "Init":
            found.setdefault(module, code.count("\n", 0, line.start("module")) + 1)
    if IMPORT_START.match(code, position):
        start = position + len(code[position:]) - len(code[position:].lstrip())
        line = code.count("\n", 0, start) + 1
        raise ToolError(f"{path}:{line}: this import is not understood")
    return found


def imports(root: Path, files: list[str]) -> Iterator[tuple[str, int, str]]:
    lines = {path: import_lines(path, (root / path).read_text()) for path in files}
    for path, modules in read_imports(root, files).items():
        if tuple(lines[path]) != modules:
            raise ToolError(f"{path}:1: import locations disagree with Lean")
        for module in modules:
            yield path, lines[path][module], module


def name_search(code: str) -> re.Pattern[str]:
    """Match a walk through the declarations of an environment that the file names as one."""
    names = set()
    for found in ENVIRONMENT_NAME.finditer(code):
        names |= {found["read"]} if found["read"] else set(re.findall(PART, found["typed"]))
    known = [rf"(?<!\.){re.escape(name)}\.constants" for name in sorted(names)]
    return re.compile(
        f"{START}(?:{'|'.join([*NAME_SEARCH[:2], *known])}){STOP}"
        f"|(?:{'|'.join(NAME_SEARCH[2:])}){STOP}"
    )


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
    for path, line, target in imports(root, files):
        source = module_name(path)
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
        if command and (PRIVATE_API.search(body) or name_search(body).search(body)):
            yield command["token"], command["many"], source.lstrip().startswith("local")


def opened_names(
    code: str, token: str, many: str | None, words: frozenset[str]
) -> Iterator[tuple[int, str]]:
    """Yield the offset and each name that a use of an access command opens.

    A list of names ends before the next command. An unknown command word counts as a name.
    """
    use = re.compile(rf"(?<![{REST}.%]){re.escape(token)}(?![{REST}%])")
    argument = re.compile(rf"\s*(?P<name>{NAME})")
    for found in use.finditer(code):
        if many is None:
            yield found.start(), ""
            continue
        position = found.end()
        while name := argument.match(code, position):
            if many and (name["name"] in words or PROJECT_COMMAND.fullmatch(name["name"])):
                break
            yield name.start("name"), name["name"]
            position = name.end()
            if not many:
                break


def private_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each private name that a file opens once, and each place that builds such a name."""
    sources = {path: (root / path).read_text() for path in files}
    shared: dict[str, str | None] = {}
    local: dict[str, dict[str, str | None]] = {}
    codes = {}
    for path, text in sources.items():
        if PRIVATE_API.search(text) or ENVIRONMENT.search(text) or IMPORT_ALL.search(text):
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
    for pattern in (PRIVATE_API, IMPORT_ALL, name_search(code)):
        for found in pattern.finditer(code):
            yield Hit(PRIVATE, path, code.count("\n", 0, found.start()) + 1, found[0].strip())
    for token, many in sorted(commands.items()):
        seen = set()
        for start, name in opened_names(code, token, many, COMMAND_WORDS | commands.keys()):
            if name not in seen:
                seen.add(name)
                line = code.count("\n", 0, start) + 1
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
