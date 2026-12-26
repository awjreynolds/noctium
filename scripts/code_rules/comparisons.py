"""Keep a comparison with Compact's in-process runtime apart from evidence of a real run."""

from __future__ import annotations

from collections.abc import Iterator
import json
from pathlib import Path
import re

from code_rules.hits import Hit
from code_rules.records import objects
from code_rules.run_records import is_record

COMPARISON = "Compact JavaScript, without proof and without ledger"
IN_PROCESS = re.compile(r"createCircuitContext|createConstructorContext|compact-runtime")
PROGRAM = re.compile(r"tests/compact/[\w./-]+\.(?:mjs|js|sh)")
GIVEN = re.compile(r"\bconst (?:\[([^\]]+)\]|(\w+)) = process\.(?:argv|env)\b")
RESOLVED = re.compile(r"\bconst (\w+) = resolve\((\w+)\)")
WRITTEN = re.compile(
    r"\bwriteFile(?:Sync)?\((?:resolve\()?(?:(\w+)\b(?!\.)|(process\.(?:env|argv)))"
)


def programs(root: Path, files: list[str]) -> dict[str, str]:
    """Return the source of each program that runs Compact's in-process runtime."""
    named = [name for name in files if PROGRAM.fullmatch(name)]
    sources = {name: (root / name).read_text() for name in named}
    return {name: text for name, text in sources.items() if IN_PROCESS.search(text)}


def writes_a_given_path(text: str) -> bool:
    """Tell whether a program writes to a path from its arguments or the environment."""
    given: set[str] = set()
    for listed, single in GIVEN.findall(text):
        given.update(re.findall(r"\w+", listed or single))
    given.update(name for name, source in RESOLVED.findall(text) if source in given)
    return any(direct or name in given for name, direct in WRITTEN.findall(text))


def comparison_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each program and record of a comparison that does not say what it is."""
    known = programs(root, files)
    for name, text in known.items():
        if not name.endswith(".sh") and writes_a_given_path(text) and COMPARISON not in text:
            yield Hit("comparison-evidence", name, 1, f'its result lacks "{COMPARISON}"')
    for name in files:
        if name.startswith("tests/") and is_record(name):
            text = (root / name).read_text()
            sources = sorted(known.keys() & set(PROGRAM.findall(text)))
            marks = [record.get("comparison") for record in objects(json.loads(text))]
            if sources and COMPARISON not in marks:
                yield Hit("comparison-evidence", name, 1, f"{sources[0]} made it")
