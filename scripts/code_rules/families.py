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


def inside(module: str) -> str | None:
    """Return the name of a module inside one of the folders of families."""
    folder, _, name = module.rpartition(".")
    return name if folder in FOLDERS else None


def family(module: str, families: list[str]) -> str | None:
    """Return the family of a module. `NumberJoin` belongs to `Number`."""
    name = inside(module) or ""
    return next((family for family in families if name.startswith(family)), None)


def family_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each family file, and each shared file, that imports another family.

    The families are the modules that the common form imports. The common form knows them all,
    so a family file may not import it either.
    """
    if FORM_FILE not in files:
        return
    common = imports(FORM_FILE, (root / FORM_FILE).read_text())
    families = [name for _, target in common if (name := inside(target))]
    for path in files:
        module = module_name(path)
        name = inside(module)
        if not path.endswith(".lean") or name is None or module == FORM:
            continue
        own = family(module, families)
        if own is None and name not in SHARED:
            yield Hit(RULE, path, 1, f"{name} belongs to no family that {FORM} imports")
        for line, target in imports(path, (root / path).read_text()):
            other = family(target, families)
            if target == FORM or other not in (None, own):
                yield Hit(RULE, path, line, f"import {target}")
