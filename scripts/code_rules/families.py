"""Keep the expression families apart, and the patterns over expressions in their readers."""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path
import re

from code_rules.hits import Hit
from code_rules.lean_coupling import imports, module_name

RULE = "family-import"
WALK = "syntax-walk"
PATTERN = re.compile(r"(?:\||\blet)\s*`\(nlexpr\|")
SURFACE = "Noctium.Frontend.Surface"
TREE = f"{SURFACE}.Tree"
TREE_FILE = "Noctium/Frontend/Surface/Tree.lean"
READERS = "Noctium/Frontend/Surface/"
FOLDERS = (SURFACE, "Noctium.Frontend.Core.Expression", "Noctium.Authoring.Expression")
HELPERS = "Shared"
SHARED = (HELPERS, "SourceText")


def below(module: str) -> list[str]:
    """Return the names of a module below one of the folders of families."""
    for folder in FOLDERS:
        if module.startswith(f"{folder}."):
            return module.removeprefix(f"{folder}.").split(".")
    return []


def inside(module: str) -> str | None:
    """Return the first name of a module below one of the folders of families."""
    return next(iter(below(module)), None)


def family(module: str, families: list[str]) -> str | None:
    """Return the family of a module. `NumberJoin` belongs to `Number`.

    The longest family name wins, so `NumberTheory` is its own family beside `Number`.
    """
    name = inside(module) or ""
    return max((found for found in families if name.startswith(found)), key=len, default=None)


def family_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each family file, and each shared file, that imports another family.

    The families are the modules that the tree imports. The tree knows them all, so only the
    shared rules of a front end may import it. A file below another file is refused: it would
    be a helper that no rule counts.
    """
    if TREE_FILE not in files:
        return
    common = imports(TREE_FILE, (root / TREE_FILE).read_text())
    families = [name for _, target in common if (name := inside(target))]
    for path in files:
        module = module_name(path)
        name = inside(module)
        if not path.endswith(".lean") or name is None or module == TREE:
            continue
        if len(below(module)) > 1:
            yield Hit(RULE, path, 1, f"{module} lies below a family; put it beside the family")
        own = family(module, families)
        if own is None and name not in SHARED:
            yield Hit(RULE, path, 1, f"{name} belongs to no family that {TREE} imports")
        for line, target in imports(path, (root / path).read_text()):
            other = family(target, families)
            if target == TREE and name != HELPERS or other not in (None, own):
                yield Hit(RULE, path, line, f"import {target}")


def walk_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each pattern over the raw syntax of an expression outside the readers."""
    for path in files:
        if path.startswith("Noctium/") and path.endswith(".lean") and not path.startswith(READERS):
            text = (root / path).read_text()
            for found in PATTERN.finditer(text):
                line = text.count("\n", 0, found.end()) + 1
                yield Hit(WALK, path, line, text.splitlines()[line - 1])
