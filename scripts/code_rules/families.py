"""Refuse a file of one expression family that imports another family."""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path

from code_rules.hits import Hit
from code_rules.lean_coupling import imports, module_name

RULE = "family-import"
SURFACE = "Noctium.Frontend.Surface"
FORM = f"{SURFACE}.Form"
FORM_FILE = "Noctium/Frontend/Surface/Form.lean"
FOLDERS = (SURFACE, "Noctium.Frontend.Core.Expression", "Noctium.Authoring.Expression")
SHARED = ("Shared", "SourceText")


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

    The families are the modules that the common form imports. The common form knows them all,
    so a family file may not import it either. A file below another file is refused: it would
    be a helper that no rule counts.
    """
    if FORM_FILE not in files:
        return
    parts = [path for path in files if path.endswith(".lean") and inside(module_name(path))]
    found: dict[str, list[tuple[int, str]]] = {path: [] for path in parts}
    for path, line, target in imports(root, parts):
        found[path].append((line, target))
    families = [name for _, target in found[FORM_FILE] if (name := inside(target))]
    for path in parts:
        module = module_name(path)
        name = inside(module)
        if module == FORM:
            continue
        if len(below(module)) > 1:
            yield Hit(RULE, path, 1, f"{module} lies below a family; put it beside the family")
        own = family(module, families)
        if own is None and name not in SHARED:
            yield Hit(RULE, path, 1, f"{name} belongs to no family that {FORM} imports")
        for line, target in found[path]:
            other = family(target, families)
            if target == FORM or other not in (None, own):
                yield Hit(RULE, path, line, f"import {target}")
