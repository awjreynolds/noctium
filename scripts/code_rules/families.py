"""Keep the expression families apart, and the patterns over expressions in their readers."""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path
import re

from code_rules.hits import Hit
from code_rules.lean_coupling import imports, module_name

RULE = "family-import"
WALK = "syntax-walk"
QUOTED = "\0"
PATTERN_START = re.compile(r"\||\b(?:let|matches|fun)\b")
PATTERN_END = re.compile(r"=>|:=|←|\bwith\b")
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
    placed = [path for path in files if path.endswith(".lean") and inside(module_name(path))]
    imported: dict[str, list[tuple[int, str]]] = {path: [] for path in placed}
    for path, line, target in imports(root, placed):
        imported[path].append((line, target))
    families = [name for _, target in imported[TREE_FILE] if (name := inside(target))]
    for path in placed:
        module = module_name(path)
        name = inside(module)
        if name is None or module == TREE:
            continue
        if len(below(module)) > 1:
            yield Hit(RULE, path, 1, f"{module} lies below a family; put it beside the family")
        own = family(module, families)
        if own is None and name not in SHARED:
            yield Hit(RULE, path, 1, f"{name} belongs to no family that {TREE} imports")
        for line, target in imported[path]:
            other = family(target, families)
            if target == TREE and name != HELPERS or other not in (None, own):
                yield Hit(RULE, path, line, f"import {target}")


def quotations(text: str) -> tuple[str, list[int]]:
    """Return the text with each quoted expression as one sign, and where each begins."""
    parts, places, here = [], [], 0
    for found in re.finditer(r"`\(\s*nlexpr\s*\|", text):
        if found.start() < here:
            continue
        end, depth = found.end(), 1
        while depth and end < len(text):
            quoted = re.compile(r'"(?:[^"\\\\]|\\\\.)*"').match(text, end)
            depth += {"(": 1, ")": -1}.get(text[end], 0)
            end = quoted.end() if quoted else end + 1
        parts += [text[here:found.start()], QUOTED]
        places.append(found.start())
        here = end
    return "".join([*parts, text[here:]]), places


def matched(text: str, sign: int) -> bool:
    """Say whether a quoted expression stands on the pattern side of an arm or a binding."""
    before = [*PATTERN_START.finditer(text, 0, sign)]
    if not before or PATTERN_END.search(text, before[-1].end(), sign):
        return False
    if before[-1][0] == "matches":
        return True
    after = PATTERN_END.search(text, sign)
    return after is not None and not re.search(r"\b(?:do|then|return)\b", text[before[-1].end():after.start()])


def walk_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each pattern over the raw syntax of an expression outside the readers."""
    for path in files:
        if path.startswith("Noctium/") and path.endswith(".lean") and not path.startswith(READERS):
            source = (root / path).read_text()
            text, places = quotations(source)
            signs = [index for index, letter in enumerate(text) if letter == QUOTED]
            for sign, place in zip(signs, places, strict=True):
                if matched(text, sign):
                    line = source.count("\n", 0, place) + 1
                    yield Hit(WALK, path, line, source.splitlines()[line - 1])
