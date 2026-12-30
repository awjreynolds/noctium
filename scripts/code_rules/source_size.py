"""Refuse a hand-written source file that is too large to load in one read."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping
from pathlib import Path

from code_rules.hits import Hit
from code_rules.sources import CODE, generated_binding

RULE = "oversized-file"
LIMIT = 50_000
PROGRAM = "scripts/code_rules/source_size.py"
DIVIDED = "scripts/code_rules/divided-files.json"


def size_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each hand-written source file over the limit. Its count is its size in bytes."""
    for name in files:
        path = root / name
        if not name.endswith(CODE) or generated_binding(path):
            continue
        size = path.stat().st_size
        if size > LIMIT:
            yield Hit(RULE, name, 1, f"{size:,} bytes, the limit is {LIMIT:,}", size)


def listed_sizes(rows: Mapping[str, Mapping[str, int]]) -> dict[str, int]:
    """Return the listed size of each file that has one."""
    return {path: rules[RULE] for path, rules in rows.items() if RULE in rules}


def raised_sizes(
    before: Mapping[str, Mapping[str, int]],
    now: Mapping[str, Mapping[str, int]],
    divided: Mapping[str, list[str]],
    base_size: Callable[[str], int],
    size_now: Callable[[str], int],
) -> list[str]:
    """Describe each listed file that is larger than the merge base allows.

    The limit of a listed file is its real size at the merge base. The number in the list is the
    size at which it joined, so a smaller file needs no new number.

    A new path is allowed only as a named part of a file that the base lists. What is left of
    that file and all its named parts must together be smaller than the file was.
    """
    joined, rows = listed_sizes(before), listed_sizes(now)
    old = {path: base_size(path) for path in joined}
    new = {path: size_now(path) for path in rows}
    problems = [
        f"{path}: the list says {size:,} bytes, {joined[path]:,} at the merge base."
        for path, size in sorted(rows.items())
        if path in joined and size > joined[path]
    ]
    parts: set[str] = set()
    for source, names in sorted(divided.items()):
        fresh = [name for name in names if name in new and name not in old]
        if not fresh:
            continue
        if source not in old:
            problems.append(f"{source}: {DIVIDED} names it, but the merge base does not list it.")
            continue
        if repeated := parts.intersection(fresh):
            problems.append(f"{min(repeated)}: {DIVIDED} names it as a part of two files.")
        parts.update(fresh)
        total = new.get(source, 0) + sum(new[name] for name in fresh)
        if total >= old[source]:
            problems.append(
                f"{source}: it and its parts have {total:,} bytes, "
                f"{old[source]:,} at the merge base. A division must make the total smaller."
            )
    for path, size in sorted(new.items()):
        if path in old and size > old[path]:
            problems.append(f"{path}: {size:,} bytes, {old[path]:,} at the merge base.")
        if path not in old and path not in parts:
            problems.append(
                f"{path}: a new file over {LIMIT:,} bytes may not join the list. Divide it, or "
                f"name it in {DIVIDED} as a part of the listed file that it comes from."
            )
    return problems
