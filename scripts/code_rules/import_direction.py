"""Refuse an import that goes from one area of the compiler to an area above it."""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path
import re

from code_rules.hits import Hit

RULE = "upward-import"
AREAS = (
    ("IR", ("Noctium.IR",)),
    ("backend", ("Noctium.Backend",)),
    ("frontend", ("Noctium.Frontend", "Noctium.Authoring")),
    ("compiler", ("Noctium.Compiler",)),
    ("verification", ("Noctium.Verification",)),
    ("tools", ("Noctium.Cli", "Noctium.Testing", "NoctiumMain")),
)
IMPORT = re.compile(
    r"^(?:public )?(?:meta )?import (?:all )?(Noctium[\w.]*)[ \t]*(?:--.*)?$", re.MULTILINE
)


def area(module: str) -> int | None:
    """Return the height of the area that holds a module, or nothing for a shared module."""
    for height, (_, roots) in enumerate(AREAS):
        if any(module == root or module.startswith(f"{root}.") for root in roots):
            return height
    return None


def import_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each import that reaches a higher area, also through shared modules."""
    texts = {
        name.removesuffix(".lean").replace("/", "."): (name, (root / name).read_text())
        for name in files
        if name.startswith("Noctium") and name.endswith(".lean")
    }
    imports = {module: IMPORT.findall(text) for module, (_, text) in texts.items()}

    def reached(module: str) -> int:
        seen, waiting = set(), [module]
        while waiting:
            current = waiting.pop()
            if current not in seen:
                seen.add(current)
                waiting += imports.get(current, [])
        return max((height for name in seen if (height := area(name)) is not None), default=0)

    for module, (name, text) in texts.items():
        own = area(module)
        if own is None:
            continue
        for found in IMPORT.finditer(text):
            above = reached(found[1])
            if above > own:
                reason = f"{AREAS[own][0]} reaches {AREAS[above][0]}: {found[0]}"
                yield Hit(RULE, name, text.count("\n", 0, found.start()) + 1, reason)
