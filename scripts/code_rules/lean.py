"""Rules for Lean source, on a scanner for its comments, strings and character literals."""

from __future__ import annotations

from collections.abc import Iterator
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from pathlib import Path
import re

from code_rules.hits import ALLOWED_COMMENT, LEAN_DEF, Hit, excuses, valid_statement

START = re.compile(
    r"""(?<![\w'!?.»])r(?P<hashes>#*)"|"|«[^»\n]*»|--[^\n]*|/-"""
    r"""|(?<![\w'!?»])'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'"""
)
BLOCK_EDGE = re.compile(r"/-|-/")
STRING_REST = re.compile(r'(?:[^"\\]|\\.)*"', re.DOTALL)
DECLARATION = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|public|noncomputable|unsafe|partial|local"
    r"|scoped)\s+)*(?:def|theorem|lemma|abbrev|structure|inductive|class|instance|example|opaque"
    r"|axiom|syntax|macro|macro_rules|elab|elab_rules|notation|run_cmd|noctium_\w+|#\w+)\b",
    re.MULTILINE,
)
RULE_COUNT = re.compile(
    r"\b(?:conditions|constraints|assertions|messages)\s*\.\s*(?:length|size)\s*(?:==|!=|=|≠)\s*"
    r"(?:\w+\s*\.\s*)*(?:conditions|constraints|assertions|messages)\s*\.\s*(?:length|size)\b"
)
RUNNER_PROSE = re.compile(
    r"(?:\b(?:reason|failure|detail|message)\s*(?:==|!=|\.\s*(?:startsWith|contains|endsWith))"
    r"|(?:\||\blet)\s*\.error)\s*$"
)
PRIVATE_NEXT = re.compile(r"\s*(?:@\[[^\]]*\]\s*)*private\b")
FUNCTION_NEXT = re.compile(r"\s*(?:@\[[^]]*\]\s*)*" + LEAN_DEF.pattern)
CONTRACT_NEXT = re.compile(r"\s*^[ \t]*noctium_(?:contract|circuit)[ \t]+[\w«]", re.MULTILINE)
GUARD_NEXT = re.compile(r"\s*#guard_msgs\b")
PATTERNS = {
    "unchecked-opcode": re.compile(r"\b0x[3-9a][0-9a-f]\b[\s)]*\+|\+\s*0x[3-9a][0-9a-f]\b", re.I),
    "partial-call-reset": re.compile(
        r"\bwith(?:\s+(?:unshielded(?:Inputs|Outputs|SpendClaims|Mints)|shielded(?:Claims|Mints))"
        r"\s*:=\s*\[\s*\],?){3,5}\s*\}"
    ),
    "unproved": re.compile(
        r"(?<![\w.])(?:sorry|axiom|native_decide|bv_decide)\b|\+native\b"
        r"|(?:\bby|[;·])[ \t]+admit\b|\n[ \t]*admit[ \t]*$|\bdebug\.skipKernelTC\s+true\b",
        re.MULTILINE,
    ),
    "outside-kernel": re.compile(
        r"\b(?:partial|unsafe)(?=\s+(?:def|instance|abbrev|opaque|inductive|structure)\b)"
        r"|\bimplemented_by\b|@\[(?:\w+,\s*)*extern\b"
    ),
    "suppressed-check": re.compile(
        r"\bset_option\s+(?:weak\.)?(?:linter\.[\w.]+|warn\.sorry)\s+false\b"
    ),
}
BUDGET = re.compile(r"\b(?:synthInstance\.)?maxHeartbeats\s+(\d[\d_]*)")
UNLIMITED = 1_000_000
NEGATIVE_TESTS = (
    "tests/Verification.lean",
    "tests/exercises/start/",
    "tests/proof-corpus/negatives/",
)
KERNEL_PATHS = ("Noctium/", "proofs/")
FILE_SYSTEM = re.compile(
    r"\bFS(?:\s*\.\s*\w+)*|\bHandle\b(?:\.\w+)*|\bIO\s*\.\s*Process\b(?:\.\w+)*"
    r"|\b(?:open|export|namespace)\b[^\n]*\bIO\b"
    r"|\b(?:writeFile|writeBinFile|withFile|createTempFile|createTempDir|removeDirAll)\b"
)
READ = "FS.readFile"
APPROVED_CALLS = ["FS.createDirAll", "FS.writeBinFile"]
ONE_WRITE = "Noctium/Compiler.lean"
WRITERS = (
    "Noctium/Cli.lean",
    "Noctium/Installation.lean",
    "Noctium/Testing.lean",
    "Noctium/Backend/AggregateFixture.lean",
)
COMPLETE_MATCHES = {
    "Noctium/Backend/Impact.lean": ("sourceNames",),
    "Noctium/Backend/Impact/GuardedEffects.lean": ("appendEffectWithActivity",),
    "Noctium/Backend/OperationJson.lean": ("operationJsonBare", "effectJson"),
    "Noctium/Backend/StateJson.lean": ("constructorStepJson",),
    "Noctium/IR/Effect.lean": ("Effect.writeTarget",),
    "Noctium/IR/EntrypointValidation.lean": ("Entrypoint.validateEffectGuard",),
    "Noctium/Semantics/EffectStep.lean": ("runGuardedEffectStep",),
}
BINDER = r"(?:[^\W\d][\w'!?]*)"
ARM = r"(?<!\|)\|(?!\|)"
DEFAULT_PATTERN = (
    rf"(?:[\s(]*(?:{BINDER}\s*@\s*(?:{BINDER}\s*:\s*)?)?[\s(]*{BINDER}"
    r"\s*(?::[^|=]*)?[\s)]*(?=\|(?!\|)|=>)|\s*(?==>))"
)
CATCH_ALL = re.compile(ARM + DEFAULT_PATTERN)
GUARDED_CATCH_ALL = re.compile(ARM + rf"\s*\.?some\s+{BINDER}\s*," + DEFAULT_PATTERN)


@dataclass(frozen=True)
class Span:
    """A comment or literal. The kind is line, block, doc, module or literal."""

    kind: str
    start: int
    end: int


def block_end(text: str, position: int) -> int:
    """Return the offset after the block comment whose body starts at position."""
    depth = 1
    while depth:
        edge = BLOCK_EDGE.search(text, position)
        if not edge:
            return len(text)
        depth += 1 if edge[0] == "/-" else -1
        position = edge.end()
    return position


def spans(text: str) -> Iterator[Span]:
    """Yield the comments and literals of a Lean source in order."""
    position = 0
    while found := START.search(text, position):
        token, start, position = found[0], found.start(), found.end()
        kind = "literal"
        if token == '"':
            rest = STRING_REST.match(text, position)
            position = rest.end() if rest else len(text)
        elif token.endswith('"') and token.startswith("r"):
            closing = text.find('"' + found["hashes"], position)
            position = len(text) if closing < 0 else closing + 1 + len(found["hashes"])
        elif token.startswith("--"):
            kind = "line"
        elif token == "/-":
            mark = text[position : position + 1]
            kind = {"-": "doc", "!": "module"}.get(mark, "block")
            position = block_end(text, position + (kind != "block"))
        yield Span(kind, start, position)


def blanked(text: str, found: list[Span]) -> str:
    """Replace comments and literals by spaces, so that every offset stays valid."""
    parts, position = [], 0
    for span in found:
        hidden = re.sub(r"[^\n]", " ", text[span.start : span.end])
        parts += [text[position : span.start], hidden]
        position = span.end
    return "".join([*parts, text[position:]])


CONTRACT = re.compile(r"^([ \t]*)noctium_(?:(?:witness_)?circuit|contract|private_state|witness)\b", re.M)
INPUT = re.compile(r"\s*private\s+(?:[\w'!?]+|«[^»]+»)\s*:")


def contract_ranges(code):
    ranges = []
    for start in CONTRACT.finditer(code):
        end = re.compile(r"^" + re.escape(start[1]) + r"end\b", re.M).search(code, start.end())
        stop = end.end() if end and not start[0].endswith("_witness") else start.end()
        ranges.append((start.start(), stop))
    return ranges


def comment_hits(path: str, text: str, code: str, found: list[Span], first: int, contract: bool) -> Iterator[Hit]:
    """Report comments, misplaced documentation and excuses."""
    declaration = DECLARATION.search(code)
    module_doc_end = declaration.start() if declaration else len(code)
    ranges = contract_ranges(code) if contract else []
    lines = text.splitlines()
    for span in found:
        if span.kind == "literal":
            continue
        body, line = text[span.start : span.end], first + text.count("\n", 0, span.start)
        yield from excuses(path, line, body)
        if ALLOWED_COMMENT.match(body):
            continue
        inside = any(start <= span.start < stop for start, stop in ranges)
        if span.kind in ("line", "block"):
            before = any(span.end <= start and not code[span.end:start].strip() for start, _ in ranges)
            if not (inside or before or (ranges and span.start < module_doc_end)):
                yield Hit("comment", path, line, body)
        elif span.kind == "module":
            if span.start >= module_doc_end and not CONTRACT_NEXT.match(text, span.end):
                yield Hit("comment", path, line, body)
            module_doc_end = 0
        elif not GUARD_NEXT.match(text, span.end):
            if inside and INPUT.match(text, span.end):
                continue
            if valid_statement(lines, line - first + 1, True):
                continue
            if PRIVATE_NEXT.match(text, span.end):
                yield Hit("private-doc", path, line, body)
            elif FUNCTION_NEXT.match(code, span.end):
                yield Hit("function-doc", path, line, body)


def applies(rule: str, path: str) -> bool:
    """Leave out the tests that need an unproved claim, and code that no theorem is about."""
    if rule == "unchecked-opcode":
        return path.startswith(("Noctium/Backend/Impact.lean", "Noctium/Backend/Impact/"))
    if rule == "unproved":
        return not path.startswith(NEGATIVE_TESTS)
    return rule != "outside-kernel" or path.startswith(KERNEL_PATHS)


def catch_all_hits(path: str, code: str) -> Iterator[Hit]:
    """Report a catch-all in a function that must name every form, and a listed name that is gone."""
    for name in COMPLETE_MATCHES.get(path, ()):
        start = re.search(rf"^(?:private\s+)?def\s+{re.escape(name)}(?![\w.'])", code, re.MULTILINE)
        if not start:
            yield Hit("silent-default", path, 1, f"no definition of {name}")
            continue
        following = DECLARATION.search(code, start.end())
        pattern = GUARDED_CATCH_ALL if name == "appendEffectWithActivity" else CATCH_ALL
        for found in pattern.finditer(code, start.end(), following.start() if following else len(code)):
            line = 1 + code.count("\n", 0, found.start())
            yield Hit("silent-default", path, line, f"{name}: {found[0].strip()}")


def write_hits(path: str, code: str) -> Iterator[Hit]:
    """Report each use of the file system in the compiler, except its one write of the output."""
    if not path.startswith("Noctium/") or path.startswith((*WRITERS, "Noctium/Verification/")):
        return
    approved = list(APPROVED_CALLS) if path == ONE_WRITE else []
    for found in FILE_SYSTEM.finditer(code):
        if found[0] == READ:
            continue
        if found[0] in approved:
            approved.remove(found[0])
        else:
            yield Hit("second-write", path, 1 + code.count("\n", 0, found.start()), found[0])


def lean_hits(path: str, text: str, first: int = 1, project: bool = False) -> Iterator[Hit]:
    """Report every rule that a Lean source breaks. The text starts at line first of the file."""
    found = list(spans(text))
    code = blanked(text, found)
    yield from comment_hits(path, text, code, found, first, project or path.startswith("examples/"))
    yield from write_hits(path, code)
    if path.startswith(("Noctium/Testing.", "Noctium/Testing/")):
        for match in RULE_COUNT.finditer(code):
            yield Hit("rule-count", path, first + text.count("\n", 0, match.start()), "rule count comparison")
        for span in found:
            if span.kind == "literal" and RUNNER_PROSE.search(code, max(0, span.start - 160), span.start):
                yield Hit("runner-prose", path, first + text.count("\n", 0, span.start), "literal diagnostic")
    if path.startswith("Noctium/Frontend"):
        for span in found:
            if span.kind == "literal" and text[max(0, span.start - 2) : span.start] == "s!":
                literal = text[span.start : span.end]
                if re.search(r"\{[^{}]*\.get(?:Tail)?Pos\?", literal):
                    yield Hit("positioned-name", path, first + text.count("\n", 0, span.start), literal)
    for rule, pattern in PATTERNS.items():
        for match in pattern.finditer(code) if applies(rule, path) else ():
            line = first + code.count("\n", 0, match.end())
            yield Hit(rule, path, line, match[0].strip())
    for match in BUDGET.finditer(code):
        limit = int(match[1].replace("_", ""))
        thousands = -(-limit // 1000) if limit else UNLIMITED
        yield Hit(
            "proof-budget", path, first + code.count("\n", 0, match.start()), match[0], thousands
        )


def file_hits(source: tuple[Path, str]) -> list[Hit]:
    """Report every rule that one Lean file breaks."""
    root, path = source
    text = (root / path).read_text()
    code = blanked(text, list(spans(text)))
    file = root / path
    project = file.name == "Contract.lean" and file.with_name("Brief.json").is_file()
    return [*lean_hits(path, text, project=project), *catch_all_hits(path, code)]


def all_file_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Read many Lean files on every core."""
    with ProcessPoolExecutor() as pool:
        for hits in pool.map(file_hits, [(root, name) for name in files], chunksize=32):
            yield from hits
